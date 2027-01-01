module

public import SymPlGH.Problem.TwoSorted.TwoSortedEncodingProperties

/-!
# Injectivity of the public fielded two-sorted input word

The nested mark lists are delimited independently of graph edges. This file
proves that the graph and every typed unary mark can be recovered uniquely
from the official word.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

private def natRowPayload (row : List ℕ) : List Alphabet :=
  [Computability.Γ'.bra] ++
    row.flatMap (fun n => Computability.Γ'.comma :: encodeNat n)

private theorem encodeNatRow_eq_payload (row : List ℕ) :
    encodeList encodeNat row =
      natRowPayload row ++ [Computability.Γ'.ket] := by
  simp [encodeList, natRowPayload]

private theorem ket_not_mem_natRowPayload (row : List ℕ) :
    Computability.Γ'.ket ∉ natRowPayload row := by
  simp [natRowPayload, encodeNat]

/-- The encoding of natural number rows is injective. -/
theorem encodeNatRow_injective :
    Function.Injective (encodeList encodeNat) := by
  intro a b h
  apply SymPlGH.Statement.encodeNatList_injective
  simpa [encodeList, SymPlGH.Statement.encodeList,
    encodeNat, SymPlGH.Statement.encodeNat] using h

private theorem encodeNatRow_prefix_cancel
    (a b : List ℕ) (tail₁ tail₂ : List Alphabet)
    (h : encodeList encodeNat a ++ tail₁ =
      encodeList encodeNat b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  rw [encodeNatRow_eq_payload, encodeNatRow_eq_payload] at h
  have hsplit :
      natRowPayload a ++ Computability.Γ'.ket :: tail₁ =
        natRowPayload b ++ Computability.Γ'.ket :: tail₂ := by
    simpa [List.append_assoc] using h
  obtain ⟨hp, ht⟩ :=
    SymPlGH.Statement.append_marker_inj Computability.Γ'.ket
      (natRowPayload a) tail₁ (natRowPayload b) tail₂
      (ket_not_mem_natRowPayload a)
      (ket_not_mem_natRowPayload b) hsplit
  have hab : encodeList encodeNat a = encodeList encodeNat b := by
    rw [encodeNatRow_eq_payload, encodeNatRow_eq_payload, hp]
  exact ⟨encodeNatRow_injective hab, ht⟩

private theorem encodeNatRows_prefix_cancel
    (a b : List (List ℕ)) (tail₁ tail₂ : List Alphabet)
    (h : encodeList (encodeList encodeNat) a ++ tail₁ =
      encodeList (encodeList encodeNat) b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  apply SymPlGH.Statement.encodeList_prefix_cancel_of_element
    (encodeList encodeNat) encodeNatRow_prefix_cancel
      a b tail₁ tail₂
  simpa [encodeList, SymPlGH.Statement.encodeList] using h

private theorem encodePair_prefix_cancel_of_noComma
    {α β : Type}
    (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (hinjA : Function.Injective encodeA)
    (hcomma : ∀ a, Computability.Γ'.comma ∉ encodeA a)
    (hprefixB : ∀ b b' tail₁ tail₂,
      encodeB b ++ tail₁ = encodeB b' ++ tail₂ →
        b = b' ∧ tail₁ = tail₂)
    (a a' : α × β) (tail₁ tail₂ : List Alphabet)
    (h : encodePair encodeA encodeB a ++ tail₁ =
      encodePair encodeA encodeB a' ++ tail₂) :
    a = a' ∧ tail₁ = tail₂ := by
  rcases a with ⟨first, second⟩
  rcases a' with ⟨first', second'⟩
  have hshape :
      Computability.Γ'.bra ::
          (encodeA first ++
            (Computability.Γ'.comma ::
              (encodeB second ++
                (Computability.Γ'.ket :: tail₁)))) =
        Computability.Γ'.bra ::
          (encodeA first' ++
            (Computability.Γ'.comma ::
              (encodeB second' ++
                (Computability.Γ'.ket :: tail₂)))) := by
    simpa [encodePair, List.append_assoc] using h
  have hbody := (List.cons.inj hshape).2
  obtain ⟨hfirstWord, hrest⟩ :=
    SymPlGH.Statement.append_marker_inj Computability.Γ'.comma
      (encodeA first)
      (encodeB second ++ Computability.Γ'.ket :: tail₁)
      (encodeA first')
      (encodeB second' ++ Computability.Γ'.ket :: tail₂)
      (hcomma first) (hcomma first') hbody
  obtain ⟨hsecond, htail⟩ :=
    hprefixB second second'
      (Computability.Γ'.ket :: tail₁)
      (Computability.Γ'.ket :: tail₂) hrest
  exact ⟨by cases hinjA hfirstWord; cases hsecond; rfl,
    (List.cons.inj htail).2⟩

private def edgePayload (edge : ℕ × ℕ) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat edge.1 ++
    [Computability.Γ'.comma] ++ encodeNat edge.2

private theorem encodeEdge_eq_payload (edge : ℕ × ℕ) :
    encodePair encodeNat encodeNat edge =
      edgePayload edge ++ [Computability.Γ'.ket] := by
  simp [encodePair, edgePayload, List.append_assoc]

private theorem ket_not_mem_edgePayload (edge : ℕ × ℕ) :
    Computability.Γ'.ket ∉ edgePayload edge := by
  simp [edgePayload, encodeNat]

private theorem encodeEdge_injective :
    Function.Injective (encodePair encodeNat encodeNat) := by
  apply SymPlGH.Statement.encodePair_injective_of_noComma
    encodeNat encodeNat encodeNat_injective encodeNat_injective
  intro n
  simp [encodeNat]

private theorem encodeEdgeList_prefix_cancel
    (a b : List (ℕ × ℕ)) (tail₁ tail₂ : List Alphabet)
    (h : encodeList (encodePair encodeNat encodeNat) a ++ tail₁ =
      encodeList (encodePair encodeNat encodeNat) b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  apply SymPlGH.Statement.encodeList_prefix_cancel_of_terminal
    (encodePair encodeNat encodeNat) edgePayload []
      encodeEdge_injective encodeEdge_eq_payload
      ket_not_mem_edgePayload a b tail₁ tail₂
  simpa [encodeList, SymPlGH.Statement.encodeList] using h

private theorem comma_not_mem_encodeUnaryNat (n : ℕ) :
    Computability.Γ'.comma ∉ encodeUnaryNat n := by
  simp [encodeUnaryNat]

private theorem encodeGraphCode_prefix_cancel
    (a b : GraphCode) (tail₁ tail₂ : List Alphabet)
    (h : encodeGraphCode a ++ tail₁ =
      encodeGraphCode b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  have hinner :
      ∀ (x y : ℕ × List (ℕ × ℕ)) (t₁ t₂ : List Alphabet),
        encodePair encodeUnaryNat
            (encodeList (encodePair encodeNat encodeNat)) x ++ t₁ =
          encodePair encodeUnaryNat
            (encodeList (encodePair encodeNat encodeNat)) y ++ t₂ →
        x = y ∧ t₁ = t₂ :=
    encodePair_prefix_cancel_of_noComma
      encodeUnaryNat (encodeList (encodePair encodeNat encodeNat))
      encodeUnaryNat_injective comma_not_mem_encodeUnaryNat
      encodeEdgeList_prefix_cancel
  have hpair := encodePair_prefix_cancel_of_noComma
    encodeUnaryNat
    (encodePair encodeUnaryNat
      (encodeList (encodePair encodeNat encodeNat)))
    encodeUnaryNat_injective comma_not_mem_encodeUnaryNat
    hinner
    (a.leftVertices, (a.rightVertices, a.edges))
    (b.leftVertices, (b.rightVertices, b.edges))
    tail₁ tail₂ (by simpa [encodeGraphCode] using h)
  exact ⟨by cases a; cases b; cases hpair.1; rfl,
    hpair.2⟩

private theorem encodePlaneInput_prefix_cancel
    (a b : PlaneInput) (tail₁ tail₂ : List Alphabet)
    (h : encodePlaneInput a ++ tail₁ =
      encodePlaneInput b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  obtain ⟨hgraph, htail⟩ := encodeGraphCode_prefix_cancel
    a.val b.val tail₁ tail₂ h
  exact ⟨Subtype.ext hgraph, htail⟩

private theorem encodePair_injective_of_firstPrefix
    {α β : Type}
    (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (hprefixA : ∀ a a' tail₁ tail₂,
      encodeA a ++ tail₁ = encodeA a' ++ tail₂ →
        a = a' ∧ tail₁ = tail₂)
    (hinjB : Function.Injective encodeB) :
    Function.Injective (encodePair encodeA encodeB) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have hshape :
      Computability.Γ'.bra ::
          (encodeA a ++
            (Computability.Γ'.comma ::
              (encodeB b ++ [Computability.Γ'.ket]))) =
        Computability.Γ'.bra ::
          (encodeA a' ++
            (Computability.Γ'.comma ::
              (encodeB b' ++ [Computability.Γ'.ket]))) := by
    simpa [encodePair, List.append_assoc] using h
  obtain ⟨ha, ht⟩ := hprefixA a a'
    (Computability.Γ'.comma ::
      (encodeB b ++ [Computability.Γ'.ket]))
    (Computability.Γ'.comma ::
      (encodeB b' ++ [Computability.Γ'.ket]))
    (List.cons.inj hshape).2
  have hb : encodeB b = encodeB b' :=
    List.append_cancel_right (List.cons.inj ht).2
  exact Prod.ext ha (hinjB hb)

/-- The encoding of lists of natural number rows is injective. -/
theorem encodeNatRows_injective :
    Function.Injective (encodeList (encodeList encodeNat)) := by
  intro a b h
  exact (encodeNatRows_prefix_cancel a b [] []
    (by simpa using h)).1

/-- The encoding of pairs of mark row lists is injective. -/
theorem encodeMarkPair_injective :
    Function.Injective
      (encodePair (encodeList (encodeList encodeNat))
        (encodeList (encodeList encodeNat))) :=
  encodePair_injective_of_firstPrefix
    (encodeList (encodeList encodeNat))
    (encodeList (encodeList encodeNat))
    encodeNatRows_prefix_cancel encodeNatRows_injective

/-- The public fielded word uniquely determines the two-sorted graph,
the placement of every unary mark and each mark's typed palette index. -/
theorem encodeFieldedInput_injective
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Function.Injective (encodeFieldedInput P) := by
  intro a b h
  have hcode :
      encodePair encodePlaneInput
          (encodePair (encodeList (encodeList encodeNat))
            (encodeList (encodeList encodeNat)))
          (a.graph,
            (List.ofFn (fun v => (a.leftMarks v).map Fin.val),
             List.ofFn (fun v => (a.rightMarks v).map Fin.val))) =
        encodePair encodePlaneInput
          (encodePair (encodeList (encodeList encodeNat))
            (encodeList (encodeList encodeNat)))
          (b.graph,
            (List.ofFn (fun v => (b.leftMarks v).map Fin.val),
             List.ofFn (fun v => (b.rightMarks v).map Fin.val))) := by
    simpa [encodeFieldedInput] using h
  have hpair := (encodePair_injective_of_firstPrefix
    encodePlaneInput
    (encodePair (encodeList (encodeList encodeNat))
      (encodeList (encodeList encodeNat)))
    encodePlaneInput_prefix_cancel encodeMarkPair_injective) hcode
  have hgraph : a.graph = b.graph := congrArg Prod.fst hpair
  have hmarks := congrArg Prod.snd hpair
  cases a with
  | mk graph aLeft aRight =>
    cases b with
    | mk graph' bLeft bRight =>
      cases hgraph
      have hleftRows := congrArg Prod.fst hmarks
      have hrightRows := congrArg Prod.snd hmarks
      have hleft : aLeft = bLeft := by
        funext v
        have hrows := List.ofFn_injective hleftRows
        exact Fin.val_injective.list_map (congrFun hrows v)
      have hright : aRight = bRight := by
        funext v
        have hrows := List.ofFn_injective hrightRows
        exact Fin.val_injective.list_map (congrFun hrows v)
      cases hleft
      cases hright
      rfl

end SymPlGH.TwoSorted
