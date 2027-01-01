module

public import SymPlGH.Decision.Loops.Nbound

/-!
# Chain lengths at the cut paths (Section 44)

An object has chain length at most `a` when it embeds isometrically in a finite
sum of words of length at most `a` in the full chains and their duals (Section 44). `ChainLengths` records, over a
loop graph,
the objects of the natural category of Section 44 with the operations used for chain lengths: the cut path of a word
of
occurrences, `X ⊗ A ⊗ Y^∨` (`sand`), `P ⊗ C ⊗ Q` (`ctx`), finite sums, isometric embeddings, and the facts of
the text: the corner exchange, the insertion and deletion embeddings of the neutral bound, and
compression to the external units. From them follow the matching bound (`ChainLengths.matching`), the neutral
bound (`ChainLengths.neutral`) and the length bound for trivial loops (`ChainLengths.cutBound_spec`).

Units are not recorded: a word of occurrences whose units do not match is the zero object, which embeds in
every sum. Where a fact needs the vertex at a cut, it takes the hypothesis that the edge string is a path.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

universe u v

/-- The edge string of a word of occurrences: its cut letters of `W` and `W^∨`, chain factors erased. -/
def edgeStr {T : Type v} {L : Type} (lab : T → Option L) (X : List T) : List L := X.filterMap lab

/-- **Chain lengths at the cut paths** (Section 44). -/
structure ChainLengths (g : LoopGraph) (k ℓ : ℕ) where
  /-- The objects of the natural category `𝒞` of Section 44. -/
  Obj : Type u
  /-- Occurrences in cut paths: a cut letter of `W` or `W^∨`, or a chain or dual chain, with its simple units. -/
  Tok : Type v
  /-- The edge letter of a cut letter of `W` or `W^∨` Theorem 44.3; `none` for a chain factor. -/
  lab : Tok → Option g.Letter
  /-- The unit object. -/
  one : Obj
  /-- The cut path of a word of occurrences. -/
  path : List Tok → Obj
  /-- `X ⊗ A ⊗ Y^∨`. -/
  sand : List Tok → Obj → List Tok → Obj
  /-- `P ⊗ C ⊗ Q`. -/
  ctx : List Tok → Obj → List Tok → Obj
  /-- Finite direct sums. -/
  sum : List Obj → Obj
  /-- Isometric embeddings in `𝒞`, up to the canonical isomorphisms of brackets. -/
  Emb : Obj → Obj → Prop
  emb_refl : ∀ A, Emb A A
  emb_trans : ∀ {A B C}, Emb A B → Emb B C → Emb A C
  /-- The unit is the empty chain word. -/
  one_emb : Emb one (sum [path []])
  /-- A cut path is the sandwich of its letters around the unit. -/
  path_eq : ∀ X, Emb (path X) (sand X one [])
  sand_nil : ∀ A, Emb (sand [] A []) A
  /-- Peeling the innermost factors (associativity of `⊗`). -/
  peel : ∀ X Y x y A, Emb (sand (X ++ [x]) A (Y ++ [y])) (sand X (sand [x] A [y]) Y)
  peel_l : ∀ X Y x A, Emb (sand (X ++ [x]) A Y) (sand X (sand [x] A []) Y)
  peel_r : ∀ X Y y A, Emb (sand X A (Y ++ [y])) (sand X (sand [] A [y]) Y)
  /-- Products add the bounds: a chain factor on the left costs one (products add the bounds). -/
  chainL : ∀ t A (a : ℕ), lab t = none →
    (∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, lab w = none) ∧ Emb A (sum (Ws.map path))) →
    ∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ a + 1 ∧ ∀ w ∈ W, lab w = none) ∧
      Emb (sand [t] A []) (sum (Ws.map path))
  /-- A chain factor on the right costs one. -/
  chainR : ∀ t A (a : ℕ), lab t = none →
    (∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, lab w = none) ∧ Emb A (sum (Ws.map path))) →
    ∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ a + 1 ∧ ∀ w ∈ W, lab w = none) ∧
      Emb (sand [] A [t]) (sum (Ws.map path))
  /-- **The corner exchange** (Section 44): two corners of the same `U` with left
  ends under the same position around an object of chain length `j` give chain length `j + 2`, by
  `z_c U (P₁⋯P_j) U^∨ z_c ≃ (P₁⋯P_j) z_c U U^∨ z_c` and the embedding of the diagonal pair into two chains. -/
  exch : ∀ t t' x P (j : ℕ), lab t = some x → lab t' = some x →
    (∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ j ∧ ∀ w ∈ W, lab w = none) ∧ Emb P (sum (Ws.map path))) →
    ∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ j + 2 ∧ ∀ w ∈ W, lab w = none) ∧
      Emb (sand [t] P [t']) (sum (Ws.map path))
  /-- **Insertion** (for the neutral bound): insert `B Z_r B^∨` by the cup of a chain path `B` of length at most
  `k - 1` and the inclusion of the unit into the witness `Z_r` of length at most `ℓ`. The edge string of the
  context is nonempty: its letters fix the vertex of the cut, which a word of chain factors alone does not. -/
  ins : ∀ (s t : Fin g.nv) (P Q : List Tok) (r : List g.Letter), (r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) →
    edgeStr lab P ++ edgeStr lab Q ≠ [] →
    g.Path s t (edgeStr lab P ++ edgeStr lab Q) → g.Path s t (edgeStr lab P ++ r ++ edgeStr lab Q) →
    ∃ B B' Z : List Tok, (∀ b ∈ B ++ B', lab b = none) ∧ B.length ≤ k - 1 ∧ B'.length ≤ k - 1 ∧
      Z.length ≤ ℓ ∧ edgeStr lab Z = r ∧ Emb (path (P ++ Q)) (path (P ++ B ++ Z ++ B' ++ Q))
  /-- **Deletion** (for the neutral bound): `H ↪ H B Z_r^∨ B^∨` in its context. -/
  del : ∀ (s t : Fin g.nv) (P H Q : List Tok) (r : List g.Letter), (r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) →
    edgeStr lab H = r → g.Path s t (edgeStr lab P ++ r ++ edgeStr lab Q) →
    g.Path s t (edgeStr lab P ++ edgeStr lab Q) →
    ∃ B Z : List Tok, (∀ b ∈ B, lab b = none) ∧ B.length ≤ k - 1 ∧ Z.length ≤ ℓ ∧ edgeStr lab Z = r ∧
      Emb (path (P ++ H ++ Q)) (ctx P (sand H (path B) (B ++ Z)) Q)
  /-- **Compression** (for the neutral bound): keep the external simple units and split the new chain words at
  their interior cuts. -/
  split : ∀ P C Q (c a : ℕ),
    (∃ Ws : List (List Tok), (∀ W ∈ Ws, W.length ≤ c ∧ ∀ w ∈ W, lab w = none) ∧ Emb C (sum (Ws.map path))) →
    (∀ W : List Tok, (∀ w ∈ W, lab w = none) → W.length ≤ c →
      ∃ Ws : List (List Tok), (∀ V ∈ Ws, V.length ≤ a ∧ ∀ w ∈ V, lab w = none) ∧
        Emb (path (P ++ W ++ Q)) (sum (Ws.map path))) →
    ∃ Ws : List (List Tok), (∀ V ∈ Ws, V.length ≤ a ∧ ∀ w ∈ V, lab w = none) ∧
      Emb (ctx P C Q) (sum (Ws.map path))

namespace ChainLengths

variable {g : LoopGraph} {k ℓ : ℕ} (C : ChainLengths.{u, v} g k ℓ)

/-- **Chain length at most `a`** (for Lemma 21.7): an isometric embedding in a finite sum of words of length at most
`a` in the chains and their duals. -/
def CL (A : C.Obj) (a : ℕ) : Prop :=
  ∃ Ws : List (List C.Tok), (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, C.lab w = none) ∧ C.Emb A (C.sum (Ws.map C.path))

variable {C}

/-- The chain length bound `CL` is monotone in the bound. -/
theorem CL.mono {A : C.Obj} {a b : ℕ} (h : C.CL A a) (hab : a ≤ b) : C.CL A b := by
  obtain ⟨Ws, hW, he⟩ := h
  exact ⟨Ws, fun W hW' => ⟨(hW W hW').1.trans hab, (hW W hW').2⟩, he⟩

/-- The chain length bound passes to embedded objects. -/
theorem CL.emb {A B : C.Obj} {a : ℕ} (he : C.Emb A B) (h : C.CL B a) : C.CL A a := by
  obtain ⟨Ws, hW, he'⟩ := h
  exact ⟨Ws, hW, C.emb_trans he he'⟩

variable (C) in
/-- The unit has chain length zero. -/
theorem CL_one : C.CL C.one 0 := ⟨[[]], by simp, C.one_emb⟩

/-- The edge string of a concatenation is the concatenation of the edge strings. -/
theorem edgeStr_append {T : Type v} {L : Type} (lab : T → Option L) (X Y : List T) :
    edgeStr lab (X ++ Y) = edgeStr lab X ++ edgeStr lab Y := by simp [edgeStr]

/-- A list of unlabelled tokens has empty edge string. -/
theorem edgeStr_chain {T : Type v} {L : Type} (lab : T → Option L) {X : List T} (h : ∀ x ∈ X, lab x = none) :
    edgeStr lab X = [] := by
  simp only [edgeStr, List.filterMap_eq_nil_iff]; exact h

/-- A list with empty edge string has no labelled entries. -/
theorem chain_of_edgeStr {T : Type v} {L : Type} (lab : T → Option L) {X : List T} (h : edgeStr lab X = []) :
    ∀ x ∈ X, lab x = none := by
  simpa only [edgeStr, List.filterMap_eq_nil_iff] using h

/-- Splitting a word of occurrences along a splitting of its edge string. -/
theorem split_edgeStr {T : Type v} {L : Type} (lab : T → Option L) :
    ∀ (X : List T) (p q : List L), edgeStr lab X = p ++ q →
      ∃ P Q, X = P ++ Q ∧ edgeStr lab P = p ∧ edgeStr lab Q = q
  | [], p, q, h => by
    have h' : p ++ q = [] := by simpa [edgeStr] using h.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h'
    exact ⟨[], [], rfl, rfl, rfl⟩
  | x :: X, p, q, h => by
    cases hx : lab x with
    | none =>
      have h' : edgeStr lab X = p ++ q := by simpa [edgeStr, hx] using h
      obtain ⟨P, Q, rfl, hP, hQ⟩ := split_edgeStr lab X p q h'
      exact ⟨x :: P, Q, rfl, by simpa [edgeStr, hx] using hP, hQ⟩
    | some l =>
      have h' : l :: edgeStr lab X = p ++ q := by simpa [edgeStr, hx] using h
      cases p with
      | nil => exact ⟨[], x :: X, rfl, rfl, by simpa [edgeStr, hx] using h'⟩
      | cons l' p =>
        simp only [List.cons_append, List.cons.injEq] at h'
        obtain ⟨rfl, h''⟩ := h'
        obtain ⟨P, Q, rfl, hP, hQ⟩ := split_edgeStr lab X p q h''
        exact ⟨x :: P, Q, rfl, by simp [edgeStr, hx, ← hP], hQ⟩

/-- **The matching bound** (for Lemma 21.7): for words of occurrences with the same edge string and `A` of chain
length at most `a`, `X A Y^∨` has chain length at most `|X| + a + |Y|`. -/
theorem matching : ∀ (n : ℕ) (X Y : List C.Tok) (A : C.Obj) (a : ℕ), X.length + Y.length = n →
    edgeStr C.lab X = edgeStr C.lab Y → C.CL A a → C.CL (C.sand X A Y) (X.length + a + Y.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y A a hn hXY hA
    rcases List.eq_nil_or_concat X with rfl | ⟨X', x, rfl⟩
    · rcases List.eq_nil_or_concat Y with rfl | ⟨Y', y, rfl⟩
      · simpa using hA.emb (C.sand_nil A)
      · -- `Y` has empty edge string: its last factor is a chain factor
        simp only [List.concat_eq_append] at hn hXY ⊢
        have hY := chain_of_edgeStr C.lab hXY.symm
        have hy : C.lab y = none := hY y (by simp)
        have h1 := C.chainR y A a hy hA
        have h2 := ih Y'.length (by simp at hn; omega) [] Y' (C.sand [] A [y]) (a + 1) (by simp)
          (by rw [edgeStr_chain C.lab (show ∀ z ∈ Y', C.lab z = none from fun z hz => hY z (by simp [hz]))]; rfl)
          h1
        refine (h2.emb (C.peel_r [] Y' y A)).mono ?_
        simp; omega
    · simp only [List.concat_eq_append] at hn hXY ⊢
      cases hx : C.lab x with
      | none =>
        have h1 := C.chainL x A a hx hA
        have he : edgeStr C.lab X' = edgeStr C.lab Y := by
          rw [← hXY, edgeStr_append]; simp [edgeStr, hx]
        have h2 := ih (X'.length + Y.length) (by simp at hn; omega) X' Y (C.sand [x] A []) (a + 1) rfl he h1
        refine (h2.emb (C.peel_l X' Y x A)).mono ?_
        simp; omega
      | some l =>
        rcases List.eq_nil_or_concat Y with rfl | ⟨Y', y, rfl⟩
        · have : edgeStr C.lab (X' ++ [x]) = [] := hXY
          rw [edgeStr_append] at this
          simp [edgeStr, hx] at this
        · simp only [List.concat_eq_append] at hn hXY ⊢
          cases hy : C.lab y with
          | none =>
            have h1 := C.chainR y A a hy hA
            have he : edgeStr C.lab (X' ++ [x]) = edgeStr C.lab Y' := by
              rw [hXY, edgeStr_append]; simp [edgeStr, hy]
            have h2 := ih ((X' ++ [x]).length + Y'.length) (by simp at hn ⊢; omega) (X' ++ [x]) Y'
              (C.sand [] A [y]) (a + 1) rfl he h1
            refine (h2.emb (C.peel_r (X' ++ [x]) Y' y A)).mono ?_
            simp; omega
          | some l' =>
            have hXY' := hXY
            rw [edgeStr_append, edgeStr_append] at hXY'
            simp only [edgeStr, List.filterMap_cons, hx, hy, List.filterMap_nil] at hXY'
            obtain ⟨he, hl⟩ := List.append_inj' hXY' rfl
            simp only [List.cons.injEq, and_true] at hl
            subst hl
            have h1 := C.exch x y l A a hx hy hA
            have h2 := ih (X'.length + Y'.length) (by simp at hn; omega) X' Y' (C.sand [x] A [y]) (a + 2)
              rfl he h1
            refine (h2.emb (C.peel X' Y' x y A)).mono ?_
            simp; omega

/-- Sandwiching between two token lists with equal edge strings adds their lengths to the chain
    length bound. -/
theorem matching' {X Y : List C.Tok} {A : C.Obj} {a : ℕ} (hXY : edgeStr C.lab X = edgeStr C.lab Y)
    (hA : C.CL A a) : C.CL (C.sand X A Y) (X.length + a + Y.length) :=
  matching _ X Y A a rfl hXY hA

/-- A chain path has chain length its length. -/
theorem CL_path_chain {B : List C.Tok} (hB : ∀ b ∈ B, C.lab b = none) : C.CL (C.path B) B.length := by
  have := matching' (C := C) (X := B) (Y := []) (by rw [edgeStr_chain C.lab hB]; rfl) (CL_one C)
  simpa using this.emb (C.path_eq B)

/-- **The neutral bound** (for Theorem 44.4): if the edge string of a cut path reduces to the empty string by `N`
elementary steps, the path has chain length at most `|X| + N (ℓ + 2k)`. A path whose edge string is already
empty is a chain path and needs no step. -/
theorem neutral : ∀ (N : ℕ) (X : List C.Tok) {s t : Fin g.nv}, g.StepIn s t N (edgeStr C.lab X) [] →
    C.CL (C.path X) (X.length + N * (ℓ + 2 * k))
  | 0, X, s, t, h => by
    obtain ⟨h0, -⟩ := h
    simpa using CL_path_chain (chain_of_edgeStr C.lab h0)
  | N + 1, X, s, t, h => by
    by_cases hX : edgeStr C.lab X = []
    · exact (CL_path_chain (chain_of_edgeStr C.lab hX)).mono (Nat.le_add_right _ _)
    obtain ⟨hu, w, hs, hw⟩ := h
    have hwp := hw.path_left
    generalize hU : edgeStr C.lab X = U at hu hs hX
    cases hs with
    | insRel p q r hr =>
      obtain ⟨P, Q, rfl, hP, hQ⟩ := split_edgeStr C.lab X p q hU
      obtain ⟨B, B', Z, hB, hl1, hl2, hl3, hZ, he⟩ :=
        C.ins s t P Q r (Or.inl hr) (by rw [hP, hQ]; exact hX) (by rw [hP, hQ]; exact hu)
          (by rw [hP, hQ]; exact hwp)
      have hstr : edgeStr C.lab (P ++ B ++ Z ++ B' ++ Q) = p ++ r ++ q := by
        simp only [edgeStr_append, hP, hQ, hZ,
          edgeStr_chain C.lab (fun b hb => hB b (List.mem_append_left _ hb)),
          edgeStr_chain C.lab (fun b hb => hB b (List.mem_append_right _ hb)), List.append_nil]
      have ih := neutral N (P ++ B ++ Z ++ B' ++ Q) (by rw [hstr]; exact hw)
      refine (ih.emb he).mono ?_
      simp only [List.length_append]; have e : (N + 1) * (ℓ + 2 * k) = N * (ℓ + 2 * k) + (ℓ + 2 * k) := Nat.succ_mul N _; generalize N * (ℓ + 2 * k) = T at e ⊢; omega
    | insPair p q a =>
      obtain ⟨P, Q, rfl, hP, hQ⟩ := split_edgeStr C.lab X p q hU
      obtain ⟨B, B', Z, hB, hl1, hl2, hl3, hZ, he⟩ :=
        C.ins s t P Q [a, g.inv1 a] (Or.inr ⟨a, rfl⟩) (by rw [hP, hQ]; exact hX) (by rw [hP, hQ]; exact hu)
          (by rw [hP, hQ]; exact hwp)
      have hstr : edgeStr C.lab (P ++ B ++ Z ++ B' ++ Q) = p ++ [a, g.inv1 a] ++ q := by
        simp only [edgeStr_append, hP, hQ, hZ,
          edgeStr_chain C.lab (fun b hb => hB b (List.mem_append_left _ hb)),
          edgeStr_chain C.lab (fun b hb => hB b (List.mem_append_right _ hb)), List.append_nil]
      have ih := neutral N (P ++ B ++ Z ++ B' ++ Q) (by rw [hstr]; exact hw)
      refine (ih.emb he).mono ?_
      simp only [List.length_append]; have e : (N + 1) * (ℓ + 2 * k) = N * (ℓ + 2 * k) + (ℓ + 2 * k) := Nat.succ_mul N _; generalize N * (ℓ + 2 * k) = T at e ⊢; omega
    | delRel p q r hr =>
      obtain ⟨PH, Q, rfl, hPH, hQ⟩ := split_edgeStr C.lab X (p ++ r) q hU
      obtain ⟨P, H, rfl, hP, hH⟩ := split_edgeStr C.lab PH p r hPH
      obtain ⟨B, Z, hB, hl1, hl2, hZ, he⟩ :=
        C.del s t P H Q r (Or.inl hr) hH (by rw [hP, hQ]; exact hu) (by rw [hP, hQ]; exact hwp)
      have hm := matching' (C := C) (X := H) (Y := B ++ Z) (A := C.path B)
        (by rw [edgeStr_append, edgeStr_chain C.lab hB, hH, hZ]; rfl) (CL_path_chain hB)
      obtain ⟨Ws, hW, hEmb⟩ := C.split P (C.sand H (C.path B) (B ++ Z)) Q _
        ((P ++ H ++ Q).length + (N + 1) * (ℓ + 2 * k)) hm (fun W hWc hWl => by
          have hstr : edgeStr C.lab (P ++ W ++ Q) = p ++ q := by
            rw [edgeStr_append, edgeStr_append, edgeStr_chain C.lab hWc, hP, hQ, List.append_nil]
          have ih := neutral N (P ++ W ++ Q) (by rw [hstr]; exact hw)
          refine ih.mono ?_
          simp only [List.length_append] at hWl ⊢; have e : (N + 1) * (ℓ + 2 * k) = N * (ℓ + 2 * k) + (ℓ + 2 * k) := Nat.succ_mul N _; generalize N * (ℓ + 2 * k) = T at e ⊢; omega)
      exact ⟨Ws, hW, C.emb_trans he hEmb⟩
    | delPair p q a =>
      obtain ⟨PH, Q, rfl, hPH, hQ⟩ := split_edgeStr C.lab X (p ++ [a, g.inv1 a]) q hU
      obtain ⟨P, H, rfl, hP, hH⟩ := split_edgeStr C.lab PH p [a, g.inv1 a] hPH
      obtain ⟨B, Z, hB, hl1, hl2, hZ, he⟩ :=
        C.del s t P H Q [a, g.inv1 a] (Or.inr ⟨a, rfl⟩) hH (by rw [hP, hQ]; exact hu) (by rw [hP, hQ]; exact hwp)
      have hm := matching' (C := C) (X := H) (Y := B ++ Z) (A := C.path B)
        (by rw [edgeStr_append, edgeStr_chain C.lab hB, hH, hZ]; rfl) (CL_path_chain hB)
      obtain ⟨Ws, hW, hEmb⟩ := C.split P (C.sand H (C.path B) (B ++ Z)) Q _
        ((P ++ H ++ Q).length + (N + 1) * (ℓ + 2 * k)) hm (fun W hWc hWl => by
          have hstr : edgeStr C.lab (P ++ W ++ Q) = p ++ q := by
            rw [edgeStr_append, edgeStr_append, edgeStr_chain C.lab hWc, hP, hQ, List.append_nil]
          have ih := neutral N (P ++ W ++ Q) (by rw [hstr]; exact hw)
          refine ih.mono ?_
          simp only [List.length_append] at hWl ⊢; have e : (N + 1) * (ℓ + 2 * k) = N * (ℓ + 2 * k) + (ℓ + 2 * k) := Nat.succ_mul N _; generalize N * (ℓ + 2 * k) = T at e ⊢; omega)
      exact ⟨Ws, hW, C.emb_trans he hEmb⟩

end ChainLengths

/-- The bound `Nbound` is monotone in its last argument. -/
theorem LoopGraph.Nbound_mono {k ℓ L L' : ℕ} (h : L ≤ L') : LoopGraph.Nbound k ℓ L ≤ LoopGraph.Nbound k ℓ L' :=
  LoopGraph.relCost_mono le_rfl le_rfl h
    (Nat.mul_le_mul_left _ (LoopGraph.coefN_mono (le_max_right ℓ 1) le_rfl le_rfl le_rfl h))

/-- **The chain length of a cut path of trivial label** (the neutral bound with the derivation
length of the count map). -/
def cutBound (k ℓ L : ℕ) : ℕ := L + LoopGraph.Nbound k ℓ L * (ℓ + 2 * k)

namespace ChainLengths

variable {g : LoopGraph} {k ℓ : ℕ} {C : ChainLengths.{u, v} g k ℓ}

end ChainLengths

/-- `cutBound` is primitive recursive. -/
theorem cutBound_primrec : Primrec fun p : ℕ × ℕ × ℕ => cutBound p.1 p.2.1 p.2.2 := by
  unfold cutBound
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hl : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.nat_add.comp hL (Primrec.nat_mul.comp LoopGraph.Nbound_primrec
    (Primrec.nat_add.comp hl (Primrec.nat_mul.comp (Primrec.const 2) hk)))

end SymPlGH.Decision.Loops
