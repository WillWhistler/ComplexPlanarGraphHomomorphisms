module

public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue

/-!
# The transport of the catalogue of the datum is a bounded fold (Section 14.10)

The current of the catalogue of the datum (`plusCatalogue`) carried past a word is the fold of the transport of the
route over its letters (`plusCatalogue_trW_nil`, `plusCatalogue_trW_append`). Past a nonempty word the current is a
transport of the route of canonical names, one of finitely many numbers, so its size exceeds that of the current by at
most a fixed bound (`plusCatalogue_trW_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Route

variable {K : Type} [Field K] [StarRing K] (κ : RouteKeyData (K := K))

/-- The names that a canonical name can be: the names and the default name. -/
def canonNames (names : List ℕ) : List ℕ := names ++ [names.headD 0]

theorem canonName_mem_canonNames (names : List ℕ) (n : ℕ) : canonName names n ∈ canonNames names := by
  unfold canonName canonNames
  split_ifs with h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **The values of the transport of the route**: the transports of the canonical letters and names. -/
def routeTrValues : List ℕ :=
  (canonNames κ.names).flatMap fun a => [false, true].flatMap fun b => (canonNames κ.names).map fun m => κ.tr (a, b) m

/-- **The bound of the sizes of the transported currents of the route.** -/
def routeTrBound : ℕ := ((routeTrValues κ).map natBitEncoding.size).sum

/-- The current of a route transport past a letter is among the values of the transport. -/
theorem routeTr_mem (L : PlanarCounting.Statement.ExactFieldPresentation) [StarRing L.K]
    (κ' : RouteKeyData (K := L.K)) (x : Letter) (M : ℕ) : routeTr κ' x M ∈ routeTrValues κ' := by
  unfold routeTr canonLetter routeTrValues
  refine List.mem_flatMap.mpr ⟨canonName κ'.names x.1, canonName_mem_canonNames _ _, ?_⟩
  refine List.mem_flatMap.mpr ⟨x.2, by cases x.2 <;> simp, ?_⟩
  exact List.mem_map.mpr ⟨canonName κ'.names M, canonName_mem_canonNames _ _, rfl⟩

/-- **The current carried past a word by the route grows by at most a fixed size.** -/
theorem trW_routeTr_size (L : PlanarCounting.Statement.ExactFieldPresentation) [StarRing L.K]
    (κ' : RouteKeyData (K := L.K)) : ∀ (W : Word) (M : ℕ),
    natBitEncoding.size (trW (routeTr κ') W M) ≤ natBitEncoding.size M + routeTrBound κ'
  | [], M => by simp [trW]
  | x :: W, M => by
      rw [trW]
      have h := List.mem_map_of_mem (f := natBitEncoding.size) (routeTr_mem L κ' x (trW (routeTr κ') W M))
      have := le_sum_of_mem h
      unfold routeTrBound
      omega

end Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- The current of the catalogue of the datum carried past no letter is the current. -/
theorem plusCatalogue_trW_nil (M : ℕ) : (plusCatalogue X B V).trW [] M = M := rfl

/-- **The current of the catalogue of the datum carried past a concatenation** is carried past the second word, then
past the first. -/
theorem plusCatalogue_trW_append (W Z : Word) (M : ℕ) :
    (plusCatalogue X B V).trW (W ++ Z) M = (plusCatalogue X B V).trW W ((plusCatalogue X B V).trW Z M) :=
  trW_append _ W Z M

/-- **The current of the catalogue of the datum grows by at most a fixed size past any word.** -/
theorem plusCatalogue_trW_size (W : Word) (M : ℕ) :
    natBitEncoding.size ((plusCatalogue X B V).trW W M) ≤
      natBitEncoding.size M + routeTrBound (routeKeyData X (routeTyping X)) :=
  trW_routeTr_size _ _ W M

end SymPlGH.Paper.Section14Record
