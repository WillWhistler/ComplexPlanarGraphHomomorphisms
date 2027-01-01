module

public import SymPlGH.Paper.Section14DiscLinkedDefs

/-!
# The letters of the composites of the nodes linked to the variables (Section 14.10, Lemma 14.55)

The parts of a map applied to a node, of a composite of two maps and of a bending of the first source letters of a map
into the front: each is the disc of one construction (C1) (`discParts`), or, for a composite whose second map is a
regrouping of the front, the disc of the first node. Their letters are linked when the term of that disc and the
juxtaposition of the construction have their letters linked.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem partsLinked_discParts_iff (Δ : Disc Letter (Piece P)) :
    PartsLinked Cat ws (discParts Δ) ↔
      PartLinked Cat ws (Disc.term (plusKinds Cat ws) Δ) ∧
        PartLinked Cat ws (Body.term (plusKinds Cat ws) (.disc Δ .nil)) := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1 Δ rfl, h2 _ rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro Δ' h; cases h; exact h1
    · intro b h; cases h; exact h2
    · intro t h; cases h

theorem partsLinked_none : PartsLinked Cat ws (⟨none, none, none⟩ : NodeParts P) :=
  by refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> cases h

/-- **The parts of a composite of two nodes** (C1) have their letters linked when, at the local tensor `l` in the port
of the first and the discs and legs `b` of the second, the disc of the construction has. -/
theorem partsLinked_compParts (na nm : NodeParts P)
    (h : ∀ l b, na.port = some l → nm.body = some b → 0 < l.atoms →
      PartLinked Cat ws (Disc.term (plusKinds Cat ws) (.local (l.src (plusKinds Cat ws)) (some l) b)) ∧
        PartLinked Cat ws (Body.term (plusKinds Cat ws) (.disc (.local (l.src (plusKinds Cat ws)) (some l) b) .nil))) :
    PartsLinked Cat ws (compParts Cat ws na nm) := by
  unfold compParts
  rcases hp : na.port with _ | l
  · exact partsLinked_none Cat ws
  rcases hb : nm.body with _ | b
  · exact partsLinked_none Cat ws
  simp only
  split_ifs with hl
  · exact (partsLinked_discParts_iff Cat ws _).2 (h l b hp hb hl)
  · exact partsLinked_none Cat ws

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) (i : ℕ)

/-- **A map applied to a node**: the reduction to the disc of the construction (C1). -/
theorem partsLinked_apply (m a : ℕ)
    (h : ∀ l b, (env a).port = some l → (env m).body = some b → 0 < l.atoms →
      PartLinked Cat ws (Disc.term (plusKinds Cat ws) (.local (l.src (plusKinds Cat ws)) (some l) b)) ∧
        PartLinked Cat ws (Body.term (plusKinds Cat ws) (.disc (.local (l.src (plusKinds Cat ws)) (some l) b) .nil))) :
    PartsLinked Cat ws (nodeParts Cat ws leg K legs G env i (.apply m a)) :=
  partsLinked_compParts Cat ws _ _ h

/-- **A composite of two maps**: the disc of the first node kept at a regrouping, else the construction (C1). -/
theorem partsLinked_mcomp (a b : ℕ)
    (hkeep : ∀ Δ, (env a).disc = some Δ →
      PartLinked Cat ws (Disc.term (plusKinds Cat ws) Δ) ∧
        PartLinked Cat ws (Body.term (plusKinds Cat ws) (.disc Δ .nil)))
    (h : ∀ l c, (env a).port = some l → (env b).body = some c → 0 < l.atoms →
      PartLinked Cat ws (Disc.term (plusKinds Cat ws) (.local (l.src (plusKinds Cat ws)) (some l) c)) ∧
        PartLinked Cat ws (Body.term (plusKinds Cat ws) (.disc (.local (l.src (plusKinds Cat ws)) (some l) c) .nil))) :
    PartsLinked Cat ws (nodeParts Cat ws leg K legs G env i (.mcomp a b)) := by
  show PartsLinked Cat ws (regroupParts Cat ws (env a) (env b) ((legs b).map Prod.snd))
  unfold regroupParts
  split
  · rename_i Δ t T hΔ _ _
    split_ifs
    · exact (partsLinked_discParts_iff Cat ws Δ).2 (hkeep Δ hΔ)
    · exact partsLinked_compParts Cat ws _ _ h
  · exact partsLinked_compParts Cat ws _ _ h

/-- **A bending of the first source letters of a map into the front**: the reduction to the disc of the construction
(C1), the cup of the dual letters beside the identity in its port, the dual letters a leg before the disc of the map. -/
theorem partsLinked_bend (a n : ℕ)
    (h : ∀ da c, (env a).disc = some da → ((legs a).bind fun la => splitItems ws n la.1) = some c →
      PartLinked Cat ws (Disc.term (plusKinds Cat ws)
          (.local (discLetters Cat ws c.2)
            (some (.tensor (.atom ((plusKinds Cat ws).cup (discLetters Cat ws (dualItems c.1))))
              (.ident (discLetters Cat ws c.2))))
            (.leg (discLetters Cat ws (dualItems c.1)) (.disc da .nil)))) ∧
        PartLinked Cat ws (Body.term (plusKinds Cat ws) (.disc
          (.local (discLetters Cat ws c.2)
            (some (.tensor (.atom ((plusKinds Cat ws).cup (discLetters Cat ws (dualItems c.1))))
              (.ident (discLetters Cat ws c.2))))
            (.leg (discLetters Cat ws (dualItems c.1)) (.disc da .nil))) .nil))) :
    PartsLinked Cat ws (nodeParts Cat ws leg K legs G env i (.bend a n)) := by
  simp only [nodeParts]
  split
  · rename_i da c hda hc
    exact (partsLinked_discParts_iff Cat ws _).2 (h da c hda hc)
  · exact partsLinked_none Cat ws

end SymPlGH.Paper.Section14Composite
