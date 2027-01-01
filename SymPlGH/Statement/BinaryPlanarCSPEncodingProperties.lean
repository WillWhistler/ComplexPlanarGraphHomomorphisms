module

public import SymPlGH.Statement.BinaryPlanarCSPDefs
public import SymPlGH.Statement.PlanarCountingEncodingProperties

/-! The public binary-CSP code has unique decoding at the level of its
certified instances. Proofs of well-formedness and planarity are erased. -/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

private theorem comma_not_mem_encodeNat (n : ℕ) :
    Computability.Γ'.comma ∉ encodeNat n := by
  simp [encodeNat]

private theorem comma_not_mem_encodeUnaryNat (n : ℕ) :
    Computability.Γ'.comma ∉ encodeUnaryNat n := by
  simp [encodeUnaryNat]

private theorem ket_not_mem_variablePayload {n : ℕ} (v : Fin n) :
    Computability.Γ'.ket ∉ encodeNat v.val := by
  simp [encodeNat]

/-- Variable encoding is injective. -/
theorem encodeVariable_injective {n : ℕ} :
    Function.Injective (encodeVariable (n := n)) := by
  intro a b h
  apply Fin.ext
  apply PlanarCounting.Statement.encodeNat_injective
  exact List.append_cancel_right h

private theorem encodeVariableList_prefix_cancel {n : ℕ}
    (xs ys : List (Fin n)) (tail₁ tail₂ : List Alphabet)
    (h : encodeList encodeVariable xs ++ tail₁ =
      encodeList encodeVariable ys ++ tail₂) :
    xs = ys ∧ tail₁ = tail₂ :=
  SymPlGH.Statement.encodeList_prefix_cancel_of_terminal
    encodeVariable (fun v : Fin n => encodeNat v.val) []
    encodeVariable_injective (fun _ => rfl)
    ket_not_mem_variablePayload xs ys tail₁ tail₂ h

/-- The encoding of variable lists is injective. -/
theorem encodeVariableList_injective {n : ℕ} :
    Function.Injective (encodeList (encodeVariable (n := n))) := by
  intro xs ys h
  exact (encodeVariableList_prefix_cancel xs ys [] [] (by simpa using h)).1

/-- The encoding of constraint occurrences is injective. -/
theorem encodeConstraintOccurrence_injective {n : ℕ} :
    Function.Injective (encodeConstraintOccurrence (n := n)) := by
  intro a b h
  have hp : (a.label, a.args) = (b.label, b.args) :=
    SymPlGH.Statement.encodePair_injective_of_noComma
      encodeNat (encodeList encodeVariable)
      PlanarCounting.Statement.encodeNat_injective
      encodeVariableList_injective comma_not_mem_encodeNat h
  cases a
  cases b
  cases hp
  rfl

private theorem encodeConstraintOccurrence_prefix_cancel {n : ℕ}
    (a b : ConstraintOccurrence n) (tail₁ tail₂ : List Alphabet)
    (h : encodeConstraintOccurrence a ++ tail₁ =
      encodeConstraintOccurrence b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  have hbody :
      encodeNat a.label ++
        Computability.Γ'.comma ::
          (encodeList encodeVariable a.args ++
            Computability.Γ'.ket :: tail₁) =
      encodeNat b.label ++
        Computability.Γ'.comma ::
          (encodeList encodeVariable b.args ++
            Computability.Γ'.ket :: tail₂) := by
    simpa [encodeConstraintOccurrence, encodePair, List.append_assoc] using h
  obtain ⟨hlabel, hrest⟩ :=
    SymPlGH.Statement.append_marker_inj Computability.Γ'.comma
      (encodeNat a.label)
      (encodeList encodeVariable a.args ++ Computability.Γ'.ket :: tail₁)
      (encodeNat b.label)
      (encodeList encodeVariable b.args ++ Computability.Γ'.ket :: tail₂)
      (comma_not_mem_encodeNat a.label)
      (comma_not_mem_encodeNat b.label) hbody
  obtain ⟨hargs, htail⟩ :=
    encodeVariableList_prefix_cancel a.args b.args
      (Computability.Γ'.ket :: tail₁)
      (Computability.Γ'.ket :: tail₂) hrest
  have hab : a = b := by
    have hl := PlanarCounting.Statement.encodeNat_injective hlabel
    cases a
    cases b
    cases hl
    cases hargs
    rfl
  exact ⟨hab, (List.cons.inj htail).2⟩

/-- Constraint list encoding is injective. -/
theorem encodeConstraintList_injective {n : ℕ} :
    Function.Injective
      (encodeList (encodeConstraintOccurrence (n := n))) := by
  intro xs ys h
  exact (SymPlGH.Statement.encodeList_prefix_cancel_of_element
    encodeConstraintOccurrence encodeConstraintOccurrence_prefix_cancel
    xs ys [] []
    (by simpa [encodeList, SymPlGH.Statement.encodeList] using h)).1

/-- The encoding of raw codes is injective. -/
theorem encodeRawCode_injective : Function.Injective encodeRawCode := by
  intro a b h
  cases a with
  | mk n cs =>
      cases b with
      | mk m ds =>
          have hbody :
              encodeUnaryNat n ++
                Computability.Γ'.comma ::
                  (encodeList encodeConstraintOccurrence cs ++
                    [Computability.Γ'.ket]) =
              encodeUnaryNat m ++
                Computability.Γ'.comma ::
                  (encodeList encodeConstraintOccurrence ds ++
                    [Computability.Γ'.ket]) := by
            simpa [encodeRawCode, encodePair, List.append_assoc] using h
          obtain ⟨hn, htail⟩ :=
            SymPlGH.Statement.append_marker_inj Computability.Γ'.comma
              (encodeUnaryNat n)
              (encodeList encodeConstraintOccurrence cs ++
                [Computability.Γ'.ket])
              (encodeUnaryNat m)
              (encodeList encodeConstraintOccurrence ds ++
                [Computability.Γ'.ket])
              (comma_not_mem_encodeUnaryNat n)
              (comma_not_mem_encodeUnaryNat m) hbody
          have hnm : n = m :=
            PlanarCounting.Statement.encodeUnaryNat_injective hn
          subst m
          have hcs : cs = ds :=
            encodeConstraintList_injective (List.append_cancel_right htail)
          subst ds
          rfl

/-- The encoding of plane inputs is injective. -/
theorem encodePlaneInput_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodePlaneInput P) := by
  intro a b h
  apply Subtype.ext
  exact encodeRawCode_injective h

end BinaryPlanarCSP.Statement
