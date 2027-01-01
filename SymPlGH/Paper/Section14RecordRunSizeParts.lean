module

public import SymPlGH.Paper.Section14RecordRunTokens
public import SymPlGH.Paper.Section14RecordProgramRunSize

/-!
# A move keeps the records small, from a few of its parts (proof of Lemma 14.23)

The roots of the trees of the vertices of a record of the run are darts (`vertexRoot_lt`). For a move of the run
(`MoveSpec`) the new record is a record of the run with at most `83 |G| + 32` more nodes of the program and
`7 (36 |G| + 20)` more nodes of the expressions; so the move keeps the records small (`MoveSpecSize`) as soon as its
dart code has five lists of one entry for each dart, it writes at most two more faces and forms, it appends its new
nodes to the expressions with detached trees of at most `A (|G| + 1)` nodes, and the numbers of the new record that
the invariants do not bound (`Record.FreeFieldsLe`: the dart code, the trees, the free numbers of the expressions and
the exponent) have at most `b + c (|G| + 1)` bits for a record of numbers of `b` bits (`moveSpecSize_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The numbers of a record that the invariants of the run do not bound**, at most `X`: the number of darts, the
entries of the dart code, the numbers of the trees, the free numbers of the nodes of the expressions and the
exponent. -/
structure Record.FreeFieldsLe (X : ℕ) (r : Record) : Prop where
  count : r.graph.count ≤ X
  left : ∀ x ∈ r.graph.left, x ≤ X
  right : ∀ x ∈ r.graph.right, x ≤ X
  names : ∀ x ∈ r.graph.cornerNames, x ≤ X
  trees : ∀ t ∈ r.rtrees, t.Payload X
  exprs : ∀ e ∈ r.exprs, e.FreeLe X
  q : r.q ≤ X

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The roots of the trees of the vertices are darts.** -/
theorem vertexRoot_lt {x : Input D} {r : Record} (h : Holds D K Kt letters decs PM x r) :
    ∀ v ∈ r.vertexTrees, v.1 < r.graph.count := by
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hD, -⟩ := h
  obtain ⟨e, -, -, -, -, -, ⟨vs, -, hvs⟩, -⟩ := hD.darts
  intro w hw
  obtain ⟨v, -, hv, -⟩ := forall₂_exists_left hvs w hw
  rw [← hv]
  exact (e v.root).isLt

/-- **The width of a record of the run after a move**, from the growth of its parts. -/
theorem width_le_of_parts {x : Input D} {r r' : Record} (hH : Holds D K Kt letters decs PM x r)
    (hH' : Holds D K Kt letters decs PM x r') (hp : r'.programNodes ≤ r.programNodes + 83 * gsize D x + 32)
    (he : r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize D x + 20)) (hgw : r'.graph.width ≤ 5 * r'.graph.count)
    (hf : r'.faces.length ≤ r.faces.length + 2) (hm : r'.forms.length ≤ r.forms.length + 2) {l : List ENode}
    (hl : r'.exprs = r.exprs ++ l) {A : ℕ} (hA : ∀ e ∈ l, ∀ t w, e = .detached t w → t.nodes ≤ A * (gsize D x + 1)) :
    r'.width ≤ r.width + (1000 + 400 * (K.arity + A)) * (gsize D x + 1) ^ 2 := by
  have hI' := hH'.1
  obtain ⟨hparts', hc'⟩ := width_parts_le hH'
  have hll : l.length ≤ 7 * (36 * gsize D x + 20) := by
    unfold Record.exprNodes at he
    rw [hl, List.length_append] at he
    omega
  have hw : ∀ e ∈ l, e.width ≤ K.arity + A * (gsize D x + 1) + 1 := by
    intro e hel
    have he' : e ∈ r'.exprs := by rw [hl]; exact List.mem_append_right _ hel
    have ha := hI'.fixedArity e he'
    have hb := hI'.exprsBelow e he'
    cases e with
    | fixed t s g =>
        have h₁ := length_le_legWord hI'.wordsNonempty s hb.1
        have h₂ := length_le_legWord hI'.wordsNonempty g hb.2
        simp only [ENode.width] at ha ⊢; omega
    | fixedMap t s g =>
        have h₁ := length_le_legWord hI'.wordsNonempty s hb.1
        have h₂ := length_le_legWord hI'.wordsNonempty g hb.2
        simp only [ENode.width] at ha ⊢; omega
    | detached t w =>
        have := hA _ hel t w rfl
        simp only [ENode.width]; omega
    | _ => simp [ENode.width]
  have hsum : (l.map ENode.width).sum ≤ l.length * (K.arity + A * (gsize D x + 1) + 1) := by
    have := List.sum_le_length_nsmul (l.map ENode.width) (K.arity + A * (gsize D x + 1) + 1)
      (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact hw e he)
    simpa using this
  have hew : r'.exprWidth = r.exprWidth + (l.map ENode.width).sum := by
    unfold Record.exprWidth; rw [hl, List.map_append, List.sum_append]
  generalize gsize D x = G at *
  have hsq : G + 1 ≤ (G + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hprod : l.length * (K.arity + A * (G + 1) + 1) ≤ 400 * (K.arity + A + 1) * (G + 1) ^ 2 := by
    have h₁ : l.length ≤ 400 * (G + 1) := by omega
    have h₂ : K.arity + A * (G + 1) + 1 ≤ (K.arity + A + 1) * (G + 1) := by nlinarith
    calc l.length * (K.arity + A * (G + 1) + 1) ≤ (400 * (G + 1)) * ((K.arity + A + 1) * (G + 1)) :=
          Nat.mul_le_mul h₁ h₂
      _ = 400 * (K.arity + A + 1) * (G + 1) ^ 2 := by ring
  have hexp : (1000 + 400 * (K.arity + A)) * (G + 1) ^ 2 =
      600 * (G + 1) ^ 2 + 400 * (K.arity + A + 1) * (G + 1) ^ 2 := by ring
  simp only [Record.programNodes, Record.exprNodes] at hp he
  unfold Record.width
  simp only [Record.programNodes, Record.exprNodes]
  rw [hexp]
  nlinarith

end Run

/-! ## The move -/

theorem four_mul_le_two_pow {b : ℕ} (hb : 4 ≤ b) : 4 * b ≤ 2 ^ b + 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  have := (Nat.lt_two_pow_self (n := k)).le
  rw [pow_add]
  omega

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A move of the run keeps the records small, from its parts**: with listed letters and bank wires at most `A`,
when the dart code after the move has five lists of one entry for each dart, the move writes at most two more faces
and forms, appends its new nodes to the expressions with detached trees of at most `A (|G| + 1)` nodes, and for a
record of numbers of `b ≥ c (|G| + 1)²` bits and at most `b` nodes of the program and of the expressions the free
numbers of the new record have at most `b + c (|G| + 1)` bits. -/
theorem moveSpecSize_of_parts {kind : MoveKind} {op : Record → ℕ → Option Record}
    (hmove : MoveSpec D K Kt letters decs PM kind op) {A c : ℕ} (hlet : ∀ a ∈ letters, a ≤ A)
    (hbank : ∀ s N, K.bank s (K.wire N) → N ≤ A)
    (hpart : ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
      op r d = some r' →
      r'.graph.width ≤ 5 * r'.graph.count ∧ r'.faces.length ≤ r.faces.length + 2 ∧
        r'.forms.length ≤ r.forms.length + 2 ∧
        (∃ l, r'.exprs = r.exprs ++ l ∧ ∀ e ∈ l, ∀ t w, e = .detached t w → t.nodes ≤ A * (gsize D x + 1)) ∧
        ∀ b, c * (gsize D x + 1) ^ 2 ≤ b → r.programNodes ≤ b → r.exprNodes ≤ b → (∀ t ∈ r.tokens, t < 2 ^ b) →
          r'.FreeFieldsLe (2 ^ (b + c * (gsize D x + 1)))) :
    MoveSpecSize D K Kt letters decs PM kind op (c + 1100 + 400 * (K.arity + A) + A) := by
  intro x r r' d hH hA hop
  have hM := hmove x r d hH hA
  rw [hop] at hM
  obtain ⟨hH', -, -, hp, he, -, -⟩ := hM
  obtain ⟨hgw, hf, hm, ⟨l, hl, hdet⟩, hfree⟩ := hpart x r r' d hH hA hop
  have hwl := width_le_of_parts hH hH' hp he hgw hf hm hl hdet
  obtain ⟨hparts', hc'⟩ := width_parts_le hH'
  have hroot := vertexRoot_lt hH'
  obtain ⟨hI', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hon, -, -⟩ := hH'
  generalize hG : gsize D x = G at *
  have hsq : G + 1 ≤ (G + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hsq1 : 1 ≤ (G + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, fun b hb hpn hen ht t htm => ?_⟩
  · have : (1000 + 400 * (K.arity + A)) * (G + 1) ^ 2 ≤ (c + 1100 + 400 * (K.arity + A) + A) * (G + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have ha1 : (c + 1100 + 400 * (K.arity + A) + A) ≤ b :=
      le_trans (Nat.le_mul_of_pos_right _ (by omega)) hb
    have hcb : c * (G + 1) ^ 2 ≤ b := le_trans (Nat.mul_le_mul_right _ (by omega)) hb
    have hbG : 1100 * (G + 1) ^ 2 ≤ b := le_trans (Nat.mul_le_mul_right _ (by omega)) hb
    have e4 : 400 * (K.arity + A) = 400 * K.arity + 400 * A := by ring
    have F := hfree b hcb hpn hen ht
    set X := 2 ^ (b + c * (G + 1)) with hX
    have h2b : 2 ^ b ≤ X := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := four_mul_le_two_pow (b := b) (by omega)
    have hX16 : 16 ≤ X := by omega
    have hcount := F.count
    have hT := tokens_allLe_of_parts (X := X) hI' hon hX16 (fun a ha => (hlet a ha).trans (by omega))
      (fun s N hN => (hbank s N hN).trans (by omega)) F.count F.left F.right F.names (by omega)
      (fun v hv => ((hroot v hv).le).trans F.count) F.trees F.exprs F.q (by
        simp only [Record.programNodes, Record.exprNodes] at hp he hpn hen
        omega)
    have h₁ := hT t htm
    have h₂ : 6 * X + 3 < 2 ^ (b + (c + 1100 + 400 * (K.arity + A) + A) * (G + 1)) := by
      have : 2 ^ (b + c * (G + 1) + 3) ≤ 2 ^ (b + (c + 1100 + 400 * (K.arity + A) + A) * (G + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have e : 2 ^ (b + c * (G + 1) + 3) = 8 * X := by rw [hX, pow_add]; ring
      omega
    omega

end Clauses

end SymPlGH.Paper.Section14Record
