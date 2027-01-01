module

public import SymPlGH.Statement.PlanarCountingCore
public import SymPlGH.Statement.EncodingProperties

/-! Injectivity of the shared exact encodings. The delimiter lemmas are
reused from the ordinary challenge's checked encoding library. -/

@[expose] public section

namespace PlanarCounting.Statement

/-- The encoding of natural numbers is injective. -/
theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  exact SymPlGH.Statement.encodeNat_injective h

/-- The encoding of field values of an exact presentation is injective. -/
theorem encodeValue_injective (F : ExactFieldPresentation) :
    Function.Injective (encodeValue F) := by
  intro x y h
  apply F.coordinates.injective
  apply List.ofFn_injective
  exact SymPlGH.Statement.encodeRatList_injective h

/-- The unary encoding of natural numbers is injective. -/
theorem encodeUnaryNat_injective : Function.Injective encodeUnaryNat := by
  intro a b h
  have hlen := congrArg List.length h
  simpa [encodeUnaryNat] using hlen

def PlanarCountingEncodingProperties.edgeCode (e : ℕ × ℕ) : List Alphabet :=
  encodePair encodeNat encodeNat e
open PlanarCountingEncodingProperties

private def edgePayload (e : ℕ × ℕ) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat e.1 ++
    [Computability.Γ'.comma] ++ encodeNat e.2

private theorem edgeCode_eq_payload (e : ℕ × ℕ) :
    edgeCode e = edgePayload e ++ [Computability.Γ'.ket] := by
  simp [edgeCode, edgePayload, encodePair, List.append_assoc]

private theorem ket_not_mem_edgePayload (e : ℕ × ℕ) :
    Computability.Γ'.ket ∉ edgePayload e := by
  simp [edgePayload, encodeNat]

private theorem comma_not_mem_encodeNat (n : ℕ) :
    Computability.Γ'.comma ∉ encodeNat n := by
  simp [encodeNat]

private theorem comma_not_mem_encodeUnaryNat (n : ℕ) :
    Computability.Γ'.comma ∉ encodeUnaryNat n := by
  simp [encodeUnaryNat]

/-- The encoding of edges is injective. -/
theorem edgeCode_injective : Function.Injective edgeCode :=
  SymPlGH.Statement.encodePair_injective_of_noComma
    encodeNat encodeNat encodeNat_injective encodeNat_injective
    comma_not_mem_encodeNat

/-- The encoding of edge lists is injective. -/
theorem edgeCodeList_injective :
    Function.Injective (encodeList edgeCode) := by
  intro xs ys h
  exact (SymPlGH.Statement.encodeList_prefix_cancel_of_terminal
    edgeCode edgePayload [] edgeCode_injective edgeCode_eq_payload
    ket_not_mem_edgePayload xs ys [] []
    (by simpa [encodeList, SymPlGH.Statement.encodeList] using h)).1

/-- The encoding of graph codes is injective. -/
theorem encodeGraphCode_injective : Function.Injective encodeGraphCode := by
  intro a b h
  have hpair : (a.vertices, a.edges) = (b.vertices, b.edges) :=
    SymPlGH.Statement.encodePair_injective_of_noComma
      encodeUnaryNat (encodeList edgeCode)
      encodeUnaryNat_injective edgeCodeList_injective
      comma_not_mem_encodeUnaryNat h
  cases a
  cases b
  cases hpair
  rfl

/-- The encoding of plane graph inputs is injective. -/
theorem encodePlaneGraphInput_injective :
    Function.Injective encodePlaneGraphInput := by
  intro a b h
  apply Subtype.ext
  exact encodeGraphCode_injective h

/-- The framed edge list is self-delimiting even when followed by an
arbitrary word. -/
theorem edgeCodeList_prefix_cancel
    (a b : List (ℕ × ℕ)) (tail₁ tail₂ : List Alphabet)
    (h : encodeList edgeCode a ++ tail₁ =
      encodeList edgeCode b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  apply SymPlGH.Statement.encodeList_prefix_cancel_of_terminal
    edgeCode edgePayload [] edgeCode_injective
      edgeCode_eq_payload ket_not_mem_edgePayload
      a b tail₁ tail₂
  simpa [encodeList, SymPlGH.Statement.encodeList] using h

/-- No encoded graph code is a proper prefix of another encoded graph
code. This lets a public list scanner recover query boundaries. -/
theorem encodeGraphCode_prefix_cancel
    (a b : GraphCode) (tail₁ tail₂ : List Alphabet)
    (h : encodeGraphCode a ++ tail₁ =
      encodeGraphCode b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  have hshape :
      Computability.Γ'.bra ::
          (encodeUnaryNat a.vertices ++
            (Computability.Γ'.comma ::
              (encodeList (encodePair encodeNat encodeNat) a.edges ++
                (Computability.Γ'.ket :: tail₁)))) =
        Computability.Γ'.bra ::
          (encodeUnaryNat b.vertices ++
            (Computability.Γ'.comma ::
              (encodeList (encodePair encodeNat encodeNat) b.edges ++
                (Computability.Γ'.ket :: tail₂)))) := by
    simpa [encodeGraphCode, encodePair, List.append_assoc] using h
  obtain ⟨hverticesWord, hrest⟩ :=
    SymPlGH.Statement.append_marker_inj Computability.Γ'.comma
      (encodeUnaryNat a.vertices)
      (encodeList edgeCode a.edges ++ Computability.Γ'.ket :: tail₁)
      (encodeUnaryNat b.vertices)
      (encodeList edgeCode b.edges ++ Computability.Γ'.ket :: tail₂)
      (comma_not_mem_encodeUnaryNat a.vertices)
      (comma_not_mem_encodeUnaryNat b.vertices)
      (List.cons.inj hshape).2
  obtain ⟨hedges, htail⟩ := edgeCodeList_prefix_cancel
    a.edges b.edges
    (Computability.Γ'.ket :: tail₁)
    (Computability.Γ'.ket :: tail₂) hrest
  have hvertices := encodeUnaryNat_injective hverticesWord
  exact ⟨by cases a; cases b; cases hvertices; cases hedges; rfl,
    (List.cons.inj htail).2⟩

/-- Plane graph encodings are prefix-free. -/
theorem encodePlaneGraphInput_prefix_cancel
    (a b : PlaneGraphInput) (tail₁ tail₂ : List Alphabet)
    (h : encodePlaneGraphInput a ++ tail₁ =
      encodePlaneGraphInput b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  obtain ⟨hgraph, htail⟩ := encodeGraphCode_prefix_cancel
    a.val b.val tail₁ tail₂ h
  exact ⟨Subtype.ext hgraph, htail⟩

/-- A public bracketed batch of GH queries is injectively encoded. -/
theorem encodePlaneGraphInputList_injective :
    Function.Injective (encodeList encodePlaneGraphInput) := by
  intro a b h
  exact (SymPlGH.Statement.encodeList_prefix_cancel_of_element
    encodePlaneGraphInput encodePlaneGraphInput_prefix_cancel
    a b [] []
    (by simpa [encodeList, SymPlGH.Statement.encodeList] using h)).1

/-- The option encoding of an injective encoding is injective. -/
theorem encodeOption_injective {α : Type}
    (encode : α → List Alphabet) (hinj : Function.Injective encode) :
    Function.Injective (encodeOption encode) := by
  intro a b h
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some _ => simp [encodeOption] at h
  | some x =>
      cases b with
      | none => simp [encodeOption] at h
      | some y =>
          have hxy : encode x = encode y :=
            (List.cons.inj h).2
          exact congrArg some (hinj hxy)

/-- The unary encoding of `n` has length `n`. -/
@[simp] theorem encodeUnaryNat_length (n : ℕ) :
    (encodeUnaryNat n).length = n := by
  simp [encodeUnaryNat]

/-- A pair is encoded with three delimiter letters plus the encodings of its two components. -/
theorem encodePair_length {α β : Type}
    (encodeA : α → List Alphabet) (encodeB : β → List Alphabet)
    (p : α × β) :
    (encodePair encodeA encodeB p).length =
      (encodeA p.1).length + (encodeB p.2).length + 3 := by
  simp [encodePair]
  omega

end PlanarCounting.Statement
