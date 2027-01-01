module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImpls

/-!
# The implementers of the gates by position

Theorem 17.1 (the implementers are unknowns of the fixed-table
system).

The implementers of the gates are indexed by one finite type of positions (`GateKey`): the gate, its line or field,
its orientation and its pair of labels. A family of implementers is a function on the positions (`GateImpls.at`,
`GateImpls.ofAt`), and an implementer can take other matrices with the same block map (`UnitImpl.withMats`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

/-- **The positions of the implementers of the gates**: an edge on the rows and on the columns, a line exchange on its
two sides, an even field on its two sides, an odd field on its two sides and an odd leaf, each at its orientation and
pair of labels. -/
abbrev GateKey (N : ℕ) (J₀ : Type) : Type :=
  (Bool × J₀ × J₀) ⊕ (Bool × J₀ × J₀) ⊕ (LineLetter N × Bool × J₀ × J₀) ⊕ (LineLetter N × Bool × J₀ × J₀) ⊕
    (Fin N × J₀ × J₀) ⊕ (Fin N × J₀ × J₀) ⊕ (Fin N × Bool × J₀ × J₀) ⊕ (Fin N × Bool × J₀ × J₀) ⊕
      (Fin N × Bool × J₀ × J₀)

/-- `GateKey N J₀` is finite. -/
instance GateKey.fintype (N : ℕ) (J₀ : Type) [Fintype J₀] : Fintype (GateKey N J₀) := by
  unfold GateKey
  infer_instance

variable {Blk : Type} {B N : ℕ} {J₀ : Type}

/-- The implementer at a position. -/
def GateImpls.at (I : GateImpls Blk B N J₀) : GateKey N J₀ → UnitImpl Blk B
  | .inl (o, a, c) => I.edgeΨ o a c
  | .inr (.inl (o, a, c)) => I.edgeΦ o a c
  | .inr (.inr (.inl (ℓ, o, a, c))) => I.exchL ℓ o a c
  | .inr (.inr (.inr (.inl (ℓ, o, a, c)))) => I.exchR ℓ o a c
  | .inr (.inr (.inr (.inr (.inl (r, a, c))))) => I.evenFieldL r a c
  | .inr (.inr (.inr (.inr (.inr (.inl (r, a, c)))))) => I.evenFieldR r a c
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c))))))) => I.oddFieldL r o a c
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c)))))))) => I.oddFieldR r o a c
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, o, a, c)))))))) => I.oddLeaf r o a c

/-- The implementers of the gates from a family on the positions. -/
def GateImpls.ofAt (f : GateKey N J₀ → UnitImpl Blk B) : GateImpls Blk B N J₀ where
  edgeΨ o a c := f (.inl (o, a, c))
  edgeΦ o a c := f (.inr (.inl (o, a, c)))
  exchL ℓ o a c := f (.inr (.inr (.inl (ℓ, o, a, c))))
  exchR ℓ o a c := f (.inr (.inr (.inr (.inl (ℓ, o, a, c)))))
  evenFieldL r a c := f (.inr (.inr (.inr (.inr (.inl (r, a, c))))))
  evenFieldR r a c := f (.inr (.inr (.inr (.inr (.inr (.inl (r, a, c)))))))
  oddFieldL r o a c := f (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c))))))))
  oddFieldR r o a c := f (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c)))))))))
  oddLeaf r o a c := f (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, o, a, c)))))))))

/-- The implementer at a position of a family on the positions is its value. -/
theorem GateImpls.at_ofAt (f : GateKey N J₀ → UnitImpl Blk B) (k : GateKey N J₀) : (GateImpls.ofAt f).at k = f k := by
  rcases k with k | k | k | k | k | k | k | k | k <;> rfl

/-- **Implementers algebraic at every position are algebraic.** -/
theorem GateImpls.ofAt_alg (f : GateKey N J₀ → UnitImpl Blk B) (h : ∀ k, (f k).Alg) : (GateImpls.ofAt f).Alg where
  edgeΨ _ _ _ := h _
  edgeΦ _ _ _ := h _
  exchL _ _ _ _ := h _
  exchR _ _ _ _ := h _
  evenFieldL _ _ _ := h _
  evenFieldR _ _ _ := h _
  oddFieldL _ _ _ _ := h _
  oddFieldR _ _ _ _ := h _
  oddLeaf _ _ _ _ := h _

/-- **An implementer with other matrices** and the same block map. -/
def UnitImpl.withMats (J : UnitImpl Blk B) (W Wi : Blk → Matrix (Fin B) (Fin B) ℂ) (h₁ : ∀ i, W i * Wi i = 1)
    (h₂ : ∀ i, Wi i * W i = 1) : UnitImpl Blk B :=
  ⟨J.blk, W, Wi, h₁, h₂⟩

/-- In the field with two elements a sum fixes either summand from the other. -/
private theorem zmod2_eq_add_of_add_eq {x y d : ZMod 2} (h : x + y = d) : x = y + d := by
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination h - y * two

/-- **The degree of an implementer of a homogeneous conjugation**: when the products of the entries of an
implementer and of its inverse at a block only join index pairs of equal total parity, for the parities `ui` of the
indices of the block and `uo` of those of its image, the implementer and its inverse are homogeneous of one degree at
that block. -/
theorem UnitImpl.deg_of_homog (I : UnitImpl Blk B) (uo ui : Fin B → ZMod 2) (hB : 0 < B) (i : Blk)
    (h : ∀ r p q s, I.W i r p * I.Wi i q s ≠ 0 → uo r + ui p = uo s + ui q) :
    ∃ δ : ZMod 2, ∀ r p, (I.W i r p ≠ 0 → uo r = ui p + δ) ∧ (I.Wi i p r ≠ 0 → uo r = ui p + δ) := by
  have h1 := congrFun (congrFun (I.mul_inv i) ⟨0, hB⟩) ⟨0, hB⟩
  simp only [Matrix.one_apply_eq] at h1
  have hW : ∃ r p, I.W i r p ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [Matrix.mul_apply, hc] at h1
  have hWi : ∃ q s, I.Wi i q s ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [Matrix.mul_apply, hc] at h1
  obtain ⟨r₀, p₀, hr₀⟩ := hW
  obtain ⟨q₀, s₀, hq₀⟩ := hWi
  refine ⟨uo s₀ + ui q₀, fun r p => ⟨fun hrp => ?_, fun hpr => ?_⟩⟩
  · exact zmod2_eq_add_of_add_eq (h r p q₀ s₀ (mul_ne_zero hrp hq₀))
  · exact zmod2_eq_add_of_add_eq ((h r₀ p₀ p r (mul_ne_zero hr₀ hpr)).symm.trans (h r₀ p₀ q₀ s₀ (mul_ne_zero hr₀ hq₀)))

end SymPlGH.Evaluation.Ordinary.TypedRecord
