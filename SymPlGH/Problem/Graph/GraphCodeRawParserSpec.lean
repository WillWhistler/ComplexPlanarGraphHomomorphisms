module

public import SymPlGH.Statement.PlanarCountingCore
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding

/-!
# An explicit raw parser for public graph codes

The public graph word has a unary vertex count and an ordered list of
binary endpoint pairs. This parser is total on arbitrary bit words and
round-trips every canonical public graph code. Its computational cost is
addressed by a separate machine theorem.
-/

@[expose] public section

namespace PlanarCounting.Statement

open SymPlGH.Bridge

/-- Read the maximal prefix of bit symbols. -/
def takeBitSymbols : List Alphabet → List Bool × List Alphabet
  | .bit value :: rest =>
      let result := takeBitSymbols rest
      (value :: result.1, result.2)
  | rest => ([], rest)

private theorem takeBitSymbols_bits_comma
    (bits : List Bool) (rest : List Alphabet) :
    takeBitSymbols
        (bits.map Computability.Γ'.bit ++ .comma :: rest) =
      (bits, .comma :: rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp [takeBitSymbols, ih]

private theorem takeBitSymbols_bits_ket
    (bits : List Bool) (rest : List Alphabet) :
    takeBitSymbols
        (bits.map Computability.Γ'.bit ++ .ket :: rest) =
      (bits, .ket :: rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp [takeBitSymbols, ih]

/-- Read one endpoint pair and leave the following word untouched. -/
def parseEdgePrefix :
    List Alphabet → Option ((ℕ × ℕ) × List Alphabet)
  | .bra :: rest =>
      let left := takeBitSymbols rest
      match left.2 with
      | .comma :: afterComma =>
          let right := takeBitSymbols afterComma
          match right.2 with
          | .ket :: tail =>
              some ((Computability.decodeNat left.1,
                Computability.decodeNat right.1), tail)
          | _ => none
      | _ => none
  | _ => none

private theorem parseEdgePrefix_encode
    (edge : ℕ × ℕ) (tail : List Alphabet) :
    parseEdgePrefix
        (encodePair encodeNat encodeNat edge ++ tail) =
      some (edge, tail) := by
  rcases edge with ⟨source, target⟩
  simp [parseEdgePrefix, encodePair, encodeNat,
    takeBitSymbols_bits_comma, takeBitSymbols_bits_ket,
    Computability.decode_encodeNat, List.append_assoc]

/-- Parse a list body with explicit fuel. The fuel only ensures termination
on malformed words; canonical inputs use less than their word length. -/
def parseEdgeListFuel :
    ℕ → List Alphabet → Option (List (ℕ × ℕ) × List Alphabet)
  | 0, _ => none
  | _ + 1, .ket :: tail => some ([], tail)
  | fuel + 1, .comma :: rest => do
      let (edge, afterEdge) ← parseEdgePrefix rest
      let (edges, tail) ← parseEdgeListFuel fuel afterEdge
      some (edge :: edges, tail)
  | _ + 1, _ => none

/-- The source-order list body, excluding its outer brackets. -/
def edgeListBody (edges : List (ℕ × ℕ)) : List Alphabet :=
  edges.flatMap fun edge => .comma ::
    encodePair encodeNat encodeNat edge

private theorem edgeListBody_length_ge (edges : List (ℕ × ℕ)) :
    edges.length ≤ (edgeListBody edges).length := by
  induction edges with
  | nil => simp [edgeListBody]
  | cons edge edges ih =>
      change edges.length ≤
        (List.flatMap
          (fun edge => .comma :: encodePair encodeNat encodeNat edge)
          edges).length at ih
      simp only [edgeListBody, List.flatMap_cons,
        List.length_append, List.length_cons]
      omega

private theorem parseEdgeListFuel_encode
    (edges : List (ℕ × ℕ)) (tail : List Alphabet)
    (fuel : ℕ) (hfuel : edges.length < fuel) :
    parseEdgeListFuel fuel
        (edgeListBody edges ++ .ket :: tail) =
      some (edges, tail) := by
  induction edges generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [parseEdgeListFuel, edgeListBody]
  | cons edge edges ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have htail : edges.length < fuel := by
            simp at hfuel
            omega
          simp only [edgeListBody, List.flatMap_cons,
            List.append_assoc, List.cons_append]
          simp only [parseEdgeListFuel, parseEdgePrefix_encode]
          have ih' :
              parseEdgeListFuel fuel
                (List.flatMap
                  (fun edge => .comma :: encodePair encodeNat encodeNat edge)
                  edges ++ .ket :: tail) =
                some (edges, tail) := by
            simpa only [edgeListBody] using ih fuel htail
          simp [ih']

/-- Count the unary vertex markers preceding the first comma. -/
def takeTrueSymbols : List Alphabet → ℕ × List Alphabet
  | .bit true :: rest =>
      let result := takeTrueSymbols rest
      (result.1 + 1, result.2)
  | rest => (0, rest)

private theorem takeTrueSymbols_unary
    (vertices : ℕ) (rest : List Alphabet) :
    takeTrueSymbols
        (encodeUnaryNat vertices ++ .comma :: rest) =
      (vertices, .comma :: rest) := by
  induction vertices with
  | zero => rfl
  | succ vertices ih =>
      change takeTrueSymbols
          (List.replicate (vertices + 1) (.bit true) ++
            .comma :: rest) =
        (vertices + 1, .comma :: rest)
      rw [List.replicate_succ]
      simp only [List.cons_append, takeTrueSymbols]
      have ih' := ih
      change takeTrueSymbols
          (List.replicate vertices (.bit true) ++ .comma :: rest) =
        (vertices, .comma :: rest) at ih'
      rw [ih']

/-- Parse the public bracketed graph word. The parser may accept some
noncanonical words; its required contract is exact recovery on canonical
encodings. -/
def parseGraphCodeWord : List Alphabet → Option GraphCode
  | .bra :: rest =>
      let vertexPart := takeTrueSymbols rest
      match vertexPart.2 with
      | .comma :: .bra :: edgeWord => do
          let (edges, remaining) ←
            parseEdgeListFuel (edgeWord.length + 1) edgeWord
          if remaining = [.ket] then
            some ⟨vertexPart.1, edges⟩
          else none
      | _ => none
  | _ => none

/-- The raw parser decodes the encoding of a graph code. -/
theorem parseGraphCodeWord_encodeGraphCode (graph : GraphCode) :
    parseGraphCodeWord (encodeGraphCode graph) = some graph := by
  rcases graph with ⟨vertices, edges⟩
  have hfuel : edges.length <
      (edgeListBody edges ++
        [Computability.Γ'.ket, Computability.Γ'.ket]).length + 1 := by
    have h := edgeListBody_length_ge edges
    simp only [List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hlist := parseEdgeListFuel_encode edges
    [Computability.Γ'.ket]
    ((edgeListBody edges ++
      [Computability.Γ'.ket, Computability.Γ'.ket]).length + 1) hfuel
  change parseEdgeListFuel _
      (edgeListBody edges ++
        Computability.Γ'.ket :: [Computability.Γ'.ket]) =
        some (edges, [Computability.Γ'.ket]) at hlist
  have hcode :
      encodeGraphCode (⟨vertices, edges⟩ : GraphCode) =
        .bra :: (encodeUnaryNat vertices ++
          .comma :: (.bra ::
            (edgeListBody edges ++
              Computability.Γ'.ket :: [Computability.Γ'.ket]))) := by
    simp [encodeGraphCode, encodePair, encodeList,
      edgeListBody, List.append_assoc]
  rw [hcode]
  have hlist' :
      parseEdgeListFuel ((edgeListBody edges).length + 2 + 1)
          (edgeListBody edges ++
            [Computability.Γ'.ket, Computability.Γ'.ket]) =
        some (edges, [Computability.Γ'.ket]) := by
    simpa only [List.length_append, List.length_cons,
      List.length_nil] using hlist
  simp [parseGraphCodeWord, takeTrueSymbols_unary, hlist']

/-- First decode three-bit statement symbols, then parse their graph
grammar. This is a concrete total function on every raw Boolean word. -/
def decodePublicGraphCodeBits (bits : List Bool) : Option GraphCode :=
  (decodeAlphabetWord bits).bind parseGraphCodeWord

/-- Decoding an encoded graph code recovers it. -/
theorem decodePublicGraphCodeBits_encodeGraphCode
    (graph : GraphCode) :
    decodePublicGraphCodeBits
        (encodeAlphabetWord (encodeGraphCode graph)) =
      some graph := by
  simp [decodePublicGraphCodeBits,
    decodeAlphabetWord_encodeAlphabetWord,
    parseGraphCodeWord_encodeGraphCode]

end PlanarCounting.Statement
