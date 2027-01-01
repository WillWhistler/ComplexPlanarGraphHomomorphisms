module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The marked wires through a compressed expression (Section 14.10, Lemma 14.55)

A **marking** of the wires through a compressed expression is a list of bits on the letters of its source and one on
the letters of its target, in the order of `runSrc` and `runTgt`, with an activity flag that records a marked wire
inside it (`BitRel`). The relation of the leaves:

* a local tensor is unmarked at its source and at its target, and inactive;
* a reader, a selection and an identity pass their bits;
* a cup of `Y` reads nothing and marks `b ++ b.reverse` at its target, a cap of `Y` reads `b.reverse ++ b`;
* a table continues the bit of the letter of its source that a passed letter of its target continues, and leaves
  every other letter of its target and the letter of its source that it continues unmarked; a marker (a crossing of
  a dualized port with itself) is unmarked;

and the activity of a leaf is whether one of its bits is marked. A juxtaposition marks the concatenations, a composite
has a marking of the middle in common; the activity is that of either part. The lists have the lengths of the sides
(`bitRel_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Bits

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- **A table is a marker**: a crossing of a dualized port with itself. -/
def IsMarker (s t : ℕ × Bool) : Bool := s.2 && t.2 && s == t

/-- **The marked wires through a table**: the bit of a passed letter of the target is that of the letter of the
source it continues; every other letter of the target and the letter of the source it continues are unmarked; a
marker is unmarked. -/
def TableBits (l : ℕ) (s t : ℕ × Bool) (bs bt : List Bool) : Prop :=
  bs.length = (portWordAt W s).length ∧ bt.length = (portWordAt W t).length ∧
    (IsMarker s t = true → (∀ b ∈ bs, b = false) ∧ ∀ b ∈ bt, b = false) ∧
    ∀ j < (portWordAt W t).length,
      (plusPasses W l s t j → bt[j]? = bs[tableCont W s (portWordAt W s).length j]?) ∧
      (¬ plusPasses W l s t j → bt[j]? = some false ∧
        (tableCont W s (portWordAt W s).length j < (portWordAt W s).length →
          bs[tableCont W s (portWordAt W s).length j]? = some false))

/-- **The marked wires through a compressed expression**, with the activity flag. -/
def BitRel : CExpr S → List Bool → List Bool → Bool → Prop
  | .occ k, bs, bt, a => bs = List.replicate (S.input k).length false ∧
      bt = List.replicate (S.output k).length false ∧ a = false
  | .read _, bs, bt, a => bt = bs ∧ bs.length = 1 ∧ a = (bs.any id || bt.any id)
  | .select ls, bs, bt, a => bt = bs ∧ bs.length = ls.length ∧ a = (bs.any id || bt.any id)
  | .identity p, bs, bt, a => bt = bs ∧ bs.length = (portWordAt W p).length ∧ a = (bs.any id || bt.any id)
  | .cup p, bs, bt, a => bs = [] ∧ (∃ u : List Bool, u.length = (portWordAt W p).length ∧ bt = u ++ u.reverse) ∧
      a = (bs.any id || bt.any id)
  | .cap p, bs, bt, a => bt = [] ∧ (∃ u : List Bool, u.length = (portWordAt W p).length ∧ bs = u.reverse ++ u) ∧
      a = (bs.any id || bt.any id)
  | .table l s t, bs, bt, a => TableBits W l s t bs bt ∧ a = (bs.any id || bt.any id)
  | .comp f g, bs, bt, a => ∃ m a₁ a₂, BitRel f bs m a₁ ∧ BitRel g m bt a₂ ∧ a = (a₁ || a₂)
  | .tensor f g, bs, bt, a => ∃ b₁ b₂ c₁ c₂ a₁ a₂, bs = b₁ ++ b₂ ∧ bt = c₁ ++ c₂ ∧ BitRel f b₁ c₁ a₁ ∧
      BitRel g b₂ c₂ a₂ ∧ a = (a₁ || a₂)

variable {W}

/-- **The lists of a marking have the lengths of the sides.** -/
theorem bitRel_length : ∀ (c : CExpr S) {bs bt : List Bool} {a : Bool}, BitRel W c bs bt a → ∀ o : ℕ,
    bs.length = (runSrc W c o).length ∧ bt.length = (runTgt W c o).length
  | .occ k, bs, bt, a, h, o => by
      obtain ⟨rfl, rfl, -⟩ := h
      simp [runSrc, runTgt, lettersAt]
  | .read _, bs, bt, a, h, o => by
      obtain ⟨rfl, h1, -⟩ := h
      simp [runSrc, runTgt, lettersAt, h1]
  | .select ls, bs, bt, a, h, o => by
      obtain ⟨rfl, h1, -⟩ := h
      simp [runSrc, runTgt, lettersAt, h1]
  | .identity p, bs, bt, a, h, o => by
      obtain ⟨rfl, h1, -⟩ := h
      simp [runSrc, runTgt, lettersAt, h1]
  | .cup p, bs, bt, a, h, o => by
      obtain ⟨rfl, ⟨u, hu, rfl⟩, -⟩ := h
      simp [runSrc, runTgt, lettersAt, hu]
  | .cap p, bs, bt, a, h, o => by
      obtain ⟨rfl, ⟨u, hu, rfl⟩, -⟩ := h
      simp [runSrc, runTgt, lettersAt, hu]
  | .table l s t, bs, bt, a, h, o => by
      obtain ⟨⟨h1, h2, -⟩, -⟩ := h
      simp [runSrc, runTgt, lettersAt, h1, h2]
  | .comp f g, bs, bt, a, h, o => by
      obtain ⟨m, a₁, a₂, h1, h2, -⟩ := h
      exact ⟨(bitRel_length f h1 o).1, (bitRel_length g h2 (o + leafCount f)).2⟩
  | .tensor f g, bs, bt, a, h, o => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, -⟩ := h
      have e1 := bitRel_length f h1 o
      have e2 := bitRel_length g h2 (o + leafCount f)
      simp only [runSrc, runTgt, List.length_append]
      omega

/-- The activity of a composite. -/
theorem bitRel_comp {f g : CExpr S} {bs m bt : List Bool} {a₁ a₂ : Bool} (h₁ : BitRel W f bs m a₁)
    (h₂ : BitRel W g m bt a₂) : BitRel W (.comp f g) bs bt (a₁ || a₂) :=
  ⟨m, a₁, a₂, h₁, h₂, rfl⟩

/-- The activity of a juxtaposition. -/
theorem bitRel_tensor {f g : CExpr S} {b₁ b₂ c₁ c₂ : List Bool} {a₁ a₂ : Bool} (h₁ : BitRel W f b₁ c₁ a₁)
    (h₂ : BitRel W g b₂ c₂ a₂) : BitRel W (.tensor f g) (b₁ ++ b₂) (c₁ ++ c₂) (a₁ || a₂) :=
  ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h₁, h₂, rfl⟩

end Bits

/-! ## Identities on lists of ports -/

section Ports

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {W : WordProgram}

/-- **The identity on a list of ports passes every marking** of the right length. -/
theorem bitRel_idPorts_of (hemp : portWordAt W (Cat.emptyAddr ws, false) = []) :
    ∀ (ps : List (ℕ × Bool)) (b : List Bool), b.length = (ps.flatMap (portWordAt W)).length →
      BitRel W (Cat.idPorts ws ps) b b (b.any id)
  | [], b, hb => by
      simp only [List.flatMap_nil, List.length_nil, List.length_eq_zero_iff] at hb
      subst hb; simp [PlusCatalogue.idPorts, BitRel, hemp]
  | [p], b, hb => by simp [PlusCatalogue.idPorts, BitRel] at hb ⊢; exact hb
  | p :: q :: ps, b, hb => by
      have hb' : b.length = (portWordAt W p).length + ((q :: ps).flatMap (portWordAt W)).length := by
        simpa using hb
      refine ⟨b.take (portWordAt W p).length, b.drop (portWordAt W p).length,
        b.take (portWordAt W p).length, b.drop (portWordAt W p).length, _, _, (List.take_append_drop _ _).symm,
        (List.take_append_drop _ _).symm, ⟨rfl, by simp; omega, rfl⟩,
        bitRel_idPorts_of hemp (q :: ps) _ (by simp only [List.length_drop]; omega), ?_⟩
      conv_lhs => rw [← List.take_append_drop (portWordAt W p).length b]
      simp only [List.any_append, Bool.or_self]

/-- **A marking of the identity on a list of ports** passes its bits. -/
theorem bitRel_idPorts (hemp : portWordAt W (Cat.emptyAddr ws, false) = []) :
    ∀ (ps : List (ℕ × Bool)) (bs bt : List Bool) (a : Bool), BitRel W (Cat.idPorts ws ps) bs bt a →
      bt = bs ∧ bs.length = (ps.flatMap (portWordAt W)).length ∧ a = bs.any id
  | [], bs, bt, a, h => by
      simp only [PlusCatalogue.idPorts, BitRel, hemp] at h
      obtain ⟨rfl, h1, rfl⟩ := h
      simp [h1]
  | [p], bs, bt, a, h => by
      simp only [PlusCatalogue.idPorts, BitRel] at h
      obtain ⟨rfl, h1, rfl⟩ := h
      simp [h1]
  | p :: q :: ps, bs, bt, a, h => by
      simp only [PlusCatalogue.idPorts, BitRel] at h
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, ⟨rfl, h1, rfl⟩, h2, rfl⟩ := h
      obtain ⟨rfl, h3, rfl⟩ := bitRel_idPorts hemp (q :: ps) b₂ c₂ a₂ h2
      refine ⟨rfl, ?_, by simp [List.any_append]⟩
      simp only [List.length_append, List.flatMap_cons] at h3 ⊢
      omega

end Ports

end SymPlGH.Paper.Section14Composite
