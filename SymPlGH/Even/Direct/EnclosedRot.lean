module

public import SymPlGH.Even.Direct.EnclosedCount
public import SymPlGH.Even.Direct.CircleCutsRot

/-!
# The enclosed strands of the atoms side by side and of a rotation

Lemma 14.23 (a rotation is the snake of the port word with the
transport of the factors) and Lemma 14.23.

A recipe written without composition, its atoms side by side, reads every letter at its source or its target
(`Expr.boundary_of_flat`), so it encloses no strand, and so does every respelling of it
(`Expr.enclosedCount_eq_zero_of_flat`); the identities of a list of words in particular (`Expr.flat_idsE`). A rotation
of the first output word of a map past its input encloses at most the strands of the transport and of the map and one
for each letter of the input of the map (`Expr.enclosedCount_rotPastE_le`), by the closed classes of its three middle
words (`Expr.closedMiddle_rotFirst`, `Expr.closedMiddle_rotSecond`, `Expr.closedMiddle_rotThird`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-! ## Atoms side by side -/

/-- **A recipe written without composition**: atoms side by side. -/
def Flat : SymPlGH.Record.Direct.Expr → Prop
  | .comp _ _ => False
  | .tensor f g => Flat f ∧ Flat g
  | _ => True

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A recipe written without composition reads every letter at its source or its target.** -/
theorem boundary_of_flat : ∀ (r : SymPlGH.Record.Direct.Expr), Flat r →
    ∀ x ∈ positions ws r, ∃ b, (x, b) ∈ srcEnds ws r ∨ (x, b) ∈ tgtEnds ws r
  | .coupon l s t, _, x, hx => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨false, Or.inl (by simp only [srcEnds, srcPos, List.mem_map]; exact ⟨x, hx, rfl⟩)⟩
      · exact ⟨true, Or.inr (by simp only [tgtEnds, tgtPos, List.map_map, List.mem_map]; exact ⟨x, hx, rfl⟩)⟩
  | .identity w, _, x, hx => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      exact ⟨false, Or.inl (by simp only [srcEnds, srcPos, List.mem_map]; exact ⟨x, hx, rfl⟩)⟩
  | .cup w, _, x, hx => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      refine ⟨true, Or.inr ?_⟩
      simp only [tgtEnds, tgtPos, List.map_append, List.mem_append, List.map_map, List.mem_map]
      exact Or.inl ⟨x, hx, rfl⟩
  | .cap w, _, x, hx => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      refine ⟨false, Or.inl ?_⟩
      simp only [srcEnds, srcPos, List.mem_append, List.mem_map]
      exact Or.inr ⟨x, hx, rfl⟩
  | .comp _ _, h, _, _ => (h : False).elim
  | .tensor f g, h, x, hx => by
      rw [positions_tensor_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨b, hb⟩ := boundary_of_flat f h.1 x hx
        refine ⟨b, ?_⟩
        simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_append, List.mem_append]
        rcases hb with hb | hb
        · exact Or.inl (Or.inl hb)
        · exact Or.inr (Or.inl hb)
      · obtain ⟨b, hb⟩ := boundary_of_flat g h.2 x hx
        refine ⟨b, ?_⟩
        simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_append, List.mem_append]
        rcases hb with hb | hb
        · exact Or.inl (Or.inr hb)
        · exact Or.inr (Or.inr hb)

/-- **A respelled recipe written without composition is written without composition.** -/
theorem flat_respellFrom (N : ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (k : ℕ), Flat r → Flat (respellFrom N k r).2
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp _ _, _, h => (h : False).elim
  | .tensor f g, k, h => by
      simp only [respellFrom]
      exact ⟨flat_respellFrom N f k h.1, flat_respellFrom N g _ h.2⟩

/-- **A recipe written without composition encloses no strand.** -/
theorem enclosedCount_eq_zero_of_flat {r : SymPlGH.Record.Direct.Expr} (h : Flat r) :
    enclosedCount ws listOne tsrc r = 0 := by
  unfold enclosedCount
  rw [enclosedStarts_eq_nil_of_boundary _ listOne tsrc
    (boundary_of_flat _ _ (flat_respellFrom ws.length r 0 h))]
  rfl

/-- **The identities of a list of words are written without composition.** -/
theorem flat_idsE (e₀ : ℕ) : ∀ as : List ℕ, Flat (idsE e₀ as)
  | [] => trivial
  | _ :: as => ⟨trivial, flat_idsE e₀ as⟩

/-! ## A rotation -/

/-- **The enclosed strands of a rotation** (Section 14): at most those of the transport and of the map, and
one for each letter of the input of the map. -/
theorem enclosedCount_rotPastE_le {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) {n : ℕ} (ha : (ws.word a).length = n) (ha' : (ws.word a').length = n)
    (hTsrc : srcLen ws T = (us.flatMap ws.word).length + n) (hTtgt : tgtLen ws T = n + srcLen ws J)
    (hJtgt : tgtLen ws J = n + (rs.flatMap ws.word).length)
    (hT : ∀ k < n, Relation.EqvGen (Conn ws listOne tsrc T) (false, (us.flatMap ws.word).length + k) (true, k))
    (hw : (rotPastE e₀ a a' us rs T J).Within ws.length) (hty : (rotPastE e₀ a a' us rs T J).Typed ws) :
    enclosedCount ws listOne tsrc (rotPastE e₀ a a' us rs T J) ≤
      enclosedCount ws listOne tsrc T + enclosedCount ws listOne tsrc J + srcLen ws J := by
  obtain ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := hw
  obtain ⟨tA, tL4, tAL4⟩ := hty
  have k1 := enclosedCount_comp_le ws listOne tsrc (f := .tensor (idsE e₀ us) (.cup a'))
    (g := .tensor T (.identity a)) ⟨hw1, hw2⟩ tA.1
  have k2 := enclosedCount_comp_le ws listOne tsrc
    (f := .comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
    (g := .tensor (.identity a') (.tensor J (.identity a))) ⟨⟨hw1, hw2⟩, hw3⟩ tA
  have k3 := enclosedCount_comp_le ws listOne tsrc
    (f := .comp (.comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
      (.tensor (.identity a') (.tensor J (.identity a))))
    (g := .tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a))) ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ ⟨tA, tL4, tAL4⟩
  have c1 : enclosedCount ws listOne tsrc (.tensor (idsE e₀ us) (.cup a')) = 0 :=
    enclosedCount_eq_zero_of_flat ws listOne tsrc ⟨flat_idsE e₀ us, trivial⟩
  have c2 := enclosedCount_tensor_le ws listOne tsrc (f := T) (g := .identity a) hw2
  have c3 := enclosedCount_tensor_le ws listOne tsrc (f := .identity a') (g := .tensor J (.identity a)) hw3
  have c3' := enclosedCount_tensor_le ws listOne tsrc (f := J) (g := .identity a) hw3.2
  have c4 : enclosedCount ws listOne tsrc (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a))) = 0 :=
    enclosedCount_eq_zero_of_flat ws listOne tsrc ⟨trivial, flat_idsE e₀ rs, trivial⟩
  rw [enclosedCount_identity] at c2 c3' c3
  have m1 := closedMiddle_rotFirst (listOne := listOne) (tsrc := tsrc) (T := T) empty ha ha' hTsrc
  have m2 := closedMiddle_rotSecond (listOne := listOne) (tsrc := tsrc) (J := J)
    (f := .comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a))) ha ha'
    (by simp only [tgtLen, hTtgt, ha])
  have m3 := closedMiddle_rotThird (listOne := listOne) (tsrc := tsrc) empty ha ha' hTsrc hTtgt hJtgt hT
  show enclosedCount ws listOne tsrc (.comp (.comp (.comp (.tensor (idsE e₀ us) (.cup a'))
    (.tensor T (.identity a))) (.tensor (.identity a') (.tensor J (.identity a))))
    (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a)))) ≤ _
  omega

end Expr

end SymPlGH.Record.Direct
