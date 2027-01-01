module

public import SymPlGH.Even.Direct.KeyVariantReads
public import SymPlGH.Even.Direct.Even.EvenReplayTable
public import SymPlGH.Even.Direct.VariantTable

/-!
# The variant codes of the replay table of an even datum

Lemma 14.24 (a carry permutes the set of labels; an old letter `X` takes `λ` to `σ_X λ`. A physical strand has the
identity permutation): the output permutation and the local primary index sit at the incoming end, with the dual index
given by the outgoing end (Lemma 14.24).

A letter of the table permutes the class variants (`tablePerm`): the carry of a tag by the permutation of its carry
(`carryVariantPerm`), its dual by the inverse, every current, pad and field current by one. The copies of the class
code (the code numbered `2`) are labelled by the class variants. The copy `v` passes the letters by the passages of
`exists_keyVariantReads` (`EvenTableLetters.variantPass`), magic arrays (`variantPass_magic`) whose dual letters carry
the label-shifted mates (`variantPass_mate`): at a carrier every copy has the class passage, at a current the
permutation is one. With these the replay table has the variant codes of the class code
(`EvenTableInputs.variantCodes`); at the passages chosen with their restriction identities (`keyVariantReads`,
`keyVariantReads_restricted`, `keyVariantReads_shared`) this is the field `variants` of the folded extraction of the
replay table (`EvenTableInputs.tableVariantCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **The permutation of the variants by a letter of the table** (for Lemma 14.32): the carry of a tag by the
permutation of its carry, its dual by the inverse, every other letter by one. -/
def tablePerm (x : Letter) : Equiv.Perm (ClassVariant D DL DR C) :=
  match keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x.1 with
  | .inl (.inl tag) => if x.2 then (carryVariantPerm D DL DR C fixed finite tag)⁻¹ else
      carryVariantPerm D DL DR C fixed finite tag
  | _ => 1

/-- **The dual letter permutes by the inverse.** -/
theorem tablePerm_dual (x : Letter) :
    tablePerm D DL DR C fixed finite (x.1, !x.2) = (tablePerm D DL DR C fixed finite x)⁻¹ := by
  obtain ⟨n, o⟩ := x
  unfold tablePerm
  dsimp only
  generalize keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) n = k
  rcases k with (tag | _ | _) | _ <;> cases o <;> simp

/-- A letter whose key is not shared by the copies permutes them by one. -/
theorem tablePerm_of_not_shared (k : EntranceTableKey D period phasePeriod DL DR) (hk : ¬ KeyVariantShared D DL DR k)
    (o : Bool) : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, o) = 1 := by
  unfold tablePerm
  dsimp only
  rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR) k]
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact (hk trivial).elim
  all_goals rfl

namespace EvenTableLetters

variable {D DL DR C} (E : EvenTableLetters D DL DR C)
  (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)

/-- The code passages of the table with the class code passed by the copy `v`. -/
def variantReads (v : ClassVariant D DL DR C) (k : EntranceTableKey D period phasePeriod DL DR) :
    (c : EntranceCode) → CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (E.Ls.word k)
      (E.Ls.currents k) (E.Ls.chart k) (E.Ts.word c) (E.Ts.currents c) (E.Ts.chart c)
  | .classCode => reads k v
  | .left => E.reads k .left
  | .right => E.reads k .right

/-- **The passages of the copy `v` of the class code through the letters of the table** (Lemma 14.24): at a
numbered letter the blocks of the passage of the copy through its key, the dual letter carrying the mates. -/
def variantPass (v : ClassVariant D DL DR C) : Blocks E.K.K :=
  keyedCodePass (ι := E.ι) (tableLetterIndex D DL DR) E.Ls E.Ts (E.variantReads reads v) .classCode

/-- **The passages of every copy are magic** (for Lemma 14.13). -/
theorem variantPass_magic (v : ClassVariant D DL DR C) :
    MagicBlocks E.dim E.oldLetters (E.codeSize 2) (E.variantPass reads v) :=
  magic_keyedCodePass _ E.Ls E.Ts (E.variantReads reads v) E.star_emb E.ι_emb (tableLetterIndex_injective D DL DR)
    E.dim (fun k => sideDim_index _ E.Ls (tableLetterIndex_injective D DL DR) k) E.oldLetters
    (fun x hx => (E.mem_oldLetters x).mp hx) .classCode

/-- At a numbered letter, the passage of a copy is the oriented block of its key. -/
theorem variantPass_index (v : ClassVariant D DL DR C) (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
    E.variantPass reads v (tableLetterIndex D DL DR k, o) =
      orientedPass (codeBlockOf E.ι E.Ls E.Ts (E.variantReads reads v) .classCode k) o :=
  codeBlocks_index _ (tableLetterIndex_injective D DL DR) _ k o

variable {reads}

/-- At a shared key every copy has the same passage. -/
theorem variantPass_shared (hshared : ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w)
    (k : EntranceTableKey D period phasePeriod DL DR) (hk : KeyVariantShared D DL DR k) (v w : ClassVariant D DL DR C)
    (o : Bool) :
    E.variantPass reads v (tableLetterIndex D DL DR k, o) = E.variantPass reads w (tableLetterIndex D DL DR k, o) := by
  rw [E.variantPass_index reads v k o, E.variantPass_index reads w k o]
  have h : E.variantReads reads v k .classCode = E.variantReads reads w k .classCode := hshared k hk v w
  unfold codeBlockOf
  rw [h]

/-- **The dual letters carry the label-shifted mates** (for Lemma 14.13): the passage of the copy `σ_x v`
through the dual of `x` is the mate of the passage of the copy `v` through `x`. -/
theorem variantPass_mate (hshared : ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w)
    (x : Letter) (hx : x.1 ∈ E.oldLetters) (v : ClassVariant D DL DR C) (j i a b : ℕ) :
    E.variantPass reads (tablePerm D DL DR C fixed finite x v) (x.1, !x.2) j i a b =
      E.variantPass reads v x i j b a := by
  obtain ⟨k, hk⟩ := (E.mem_oldLetters x.1).mp hx
  have mate := keyedCodePass_mate (ι := E.ι) (tableLetterIndex D DL DR) E.Ls E.Ts (E.variantReads reads v)
    (tableLetterIndex_injective D DL DR) .classCode x ⟨k, hk⟩ j i a b
  obtain ⟨y, o⟩ := x
  simp only at hk
  subst hk
  dsimp only at mate ⊢
  by_cases hs : KeyVariantShared D DL DR k
  · rw [E.variantPass_shared hshared k hs _ v]
    exact mate
  · rw [tablePerm_of_not_shared D DL DR C fixed finite k hs o, Equiv.Perm.one_apply]
    exact mate

end EvenTableLetters

namespace EvenTableInputs

variable {D DL DR C} {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)]
  [Fintype Cat] (I : EvenTableInputs E St Cat)

/-- **The variant codes of the replay table of an even datum** (for Lemma 14.13): the copies of the
class code labelled by the class variants, permuted by the letters as their carries, passing the letters by the
passages of the copies. -/
def variantCodes (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)
    (hshared : ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w) :
    (I.replayTable FD typing).VariantCodes :=
  haveI : Finite (ClassVariant D DL DR C) := (classVariants_finite D DL DR C finite).to_subtype
  letI : Fintype (ClassVariant D DL DR C) := Fintype.ofFinite _
  letI : DecidableEq (ClassVariant D DL DR C) := Classical.decEq _
  { code := 2
    code_le := le_rfl
    Label := ClassVariant D DL DR C
    perm := tablePerm D DL DR C fixed finite
    pass := E.variantPass reads
    size := Fintype.card (ClassVariant D DL DR C) * E.codeSize 2
    index := (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)).trans finProdFinEquiv
    magic := E.variantPass_magic reads
    dual := fun x _ => tablePerm_dual D DL DR C fixed finite x
    mate := fun x hx v j i a b => E.variantPass_mate fixed finite hshared x hx v j i a b }

end EvenTableInputs

section Chosen

/-- **The passages of the copies through the letters, chosen** (Lemma 14.24): one actual passage of every
copy through every letter with its restriction identity, the same for all copies at the shared keys. -/
def keyVariantReads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode :=
  Classical.choose (exists_keyVariantReads D DL DR C fixed finite)

/-- The variant reads of a key are restricted. -/
theorem keyVariantReads_restricted (k : EntranceTableKey D period phasePeriod DL DR) (v : ClassVariant D DL DR C) :
    KeyVariantRestricted D DL DR C k v (keyVariantReads D DL DR C fixed finite k v) :=
  (Classical.choose_spec (exists_keyVariantReads D DL DR C fixed finite)).1 k v

/-- The variant reads of a shared key do not depend on the variant. -/
theorem keyVariantReads_shared (k : EntranceTableKey D period phasePeriod DL DR) (hk : KeyVariantShared D DL DR k)
    (v w : ClassVariant D DL DR C) :
    keyVariantReads D DL DR C fixed finite k v = keyVariantReads D DL DR C fixed finite k w :=
  (Classical.choose_spec (exists_keyVariantReads D DL DR C fixed finite)).2 k hk v w

end Chosen

namespace EvenTableInputs

variable {D DL DR C} {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)]
  [Fintype Cat] (I : EvenTableInputs E St Cat)

/-- **The variant codes of the replay table at the chosen passages of the copies** (for Lemma 14.13):
the field `variants` of the folded extraction of the replay table, the variants numbered by their finiteness. -/
def tableVariantCodes (FD : I.FieldDecoderSquares) (typing : RouteTyping) : (I.replayTable FD typing).VariantCodes :=
  I.variantCodes fixed finite FD typing (keyVariantReads D DL DR C fixed finite)
    (keyVariantReads_shared D DL DR C fixed finite)

end EvenTableInputs

end SymPlGH.Record.Direct
