module

public import SymPlGH.Even.Direct.Route.RouteReaderHandle
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafSupports

/-!
# The blocks of the leaves of kind F of the route as a program

See Lemma 14.36 (at a fixed local node the support at a column is the union, over the readings at its
bounded local legs and occurrences that the table sends to a nonzero row, of the sets where the local readings take
those values), with Lemma 12.4, in polynomial time.

The leaves of kind F are the occurrences, the readers, the layers of readers and the occurrences read at their output
(`IsReaderBlock`). Those of at most `mV` variables are finitely many (`leafBlocksF`, `mem_leafBlocksF`): the
occurrences and the blocks read by the readers (`rdBlocks`). The template of the block of such a leaf
(`leafTmplF`) depends on its expression and its right lift only, so the templates are a fixed table on the tokens of
these leaves and the right lifts (`leafKeysF`, `leafTmplTabP`), read through the parse of the tokens
(`leafTmplTabProgram_run`). The block of a leaf is its template placed at the first fibre of its legs, after the fibres of
the legs of the earlier tokens (`leafBlockFP`, `leafBlockFP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)

section Blocks

variable {L : ExactFieldPresentation} (R₀ : RecordDatum L)

/-- **The leaves of kind F of at most `mV` variables** (Lemma 14.36): the occurrences and the blocks read by the
readers. -/
def leafBlocksF (mV : ℕ) : List (CExpr R₀.signature) :=
  (List.finRange R₀.signature.coupons).map CExpr.occ ++ rdBlocks R₀ mV

/-- **A leaf of kind F of at most `mV` variables is among `leafBlocksF`.** -/
theorem mem_leafBlocksF (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)
    {mV : ℕ} {c : CExpr R₀.signature} (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carriesC isIslandC c)
    (hnv : nVars c ≤ mV) : c ∈ leafBlocksF R₀ mV := by
  unfold leafBlocksF
  rcases hF with ⟨k, rfl⟩ | hF
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  · exact List.mem_append_right _ (mem_rdBlocks R₀ carriesC isIslandC hF hnv)

end Blocks

section Tables

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  (W : WordLines M) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion R₀.signature)
  (VC : WordClasses T M) {r₀ : ℕ} (V : List (Fin r₀)) (By B : ℕ)

/-- **The keys of the templates of the leaves of kind F of at most `mV` variables**: their tokens and a right lift. -/
def leafKeysF (mV : ℕ) : List (List CToken × H) :=
  (leafBlocksF R₀ mV).flatMap fun s => (Finset.univ : Finset H).toList.map fun ρ => (s.tokens, ρ)

/-- The template at a key, read through the parse of its tokens. -/
def leafTmplAt (key : List CToken × H) : List (List (List (Bool × ℕ))) :=
  match CExpr.parse (S := R₀.signature) key.1 with
  | some c => leafTmplF W T readers hreaders mat A act couponOutL hsize code hrL X VC By key.2 c V B
  | none => []

/-- **The table of the templates of the leaves of kind F** (Lemma 14.36): a fixed table on the keys of the leaves of at
most `mV` variables. -/
def leafTmplTabP (mV : ℕ) : Program (List CToken × H) (List (List (List (Bool × ℕ))))
    (prodBitEncoding (listBitEncoding ctokenBits) (liftBits H))
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding BB NB)))) :=
  fixedFiniteValueTableProgram _ _ (leafKeysF R₀ mV)
    (leafTmplAt W R₀ T readers hreaders mat A act couponOutL hsize code hrL X VC V By B) []

/-- **The table of the templates returns the template of a leaf of kind F** of at most `mV` variables, at its tokens
and its right lift. -/
theorem leafTmplTabProgram_run (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)
    {mV : ℕ} {c : CExpr R₀.signature} (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carriesC isIslandC c)
    (hnv : nVars c ≤ mV) (ρ : H) :
    (leafTmplTabP W R₀ T readers hreaders mat A act couponOutL hsize code hrL X VC V By B mV).run (c.tokens, ρ) =
      leafTmplF W T readers hreaders mat A act couponOutL hsize code hrL X VC By ρ c V B := by
  have hmem : (c.tokens, ρ) ∈ leafKeysF R₀ (H := H) mV :=
    List.mem_flatMap.mpr ⟨c, mem_leafBlocksF R₀ carriesC isIslandC hF hnv, List.mem_map.mpr ⟨ρ, by simp, rfl⟩⟩
  rw [leafTmplTabP, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem]
  simp only [leafTmplAt, CExpr.parse_tokens]

variable {E : Type} (eE : BitEncoding E) (BaseP : Program E ℕ eE NB)
  (slP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits))

/-- **The block of the leaf of kind F at a token, as a program** (Lemma 14.36): the template of the table at
the tokens of the subterm at the token (`slP`) and the right lift of the site, placed at the first fibre of the legs of
the token, `B · |V|` fibres per earlier token after the base `BaseP`. -/
def leafBlockFP (mV : ℕ) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H)) (foldDefsBits r₀) :=
  let t : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB :=
    (projectFirst _ _).comp (projectSecond _ _)
  let ρ : Program (E × (ℕ × ℕ × H × H)) H (prodBitEncoding eE (EvenProg.siteDBits H)) (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  EvenProg.placeTemplateProgram
    (addP (BaseP.comp (projectFirst _ _)) (multiplication.comp (t.fanout (constant _ NB (B * V.length)))))
    (constant _ NB 0)
    ((leafTmplTabP W R₀ T readers hreaders mat A act couponOutL hsize code hrL X VC V By B mV).comp
      ((slP.comp ((projectFirst _ _).fanout t)).fanout ρ))

/-- Running the leaf block program returns the block of the leaf of kind F. -/
theorem leafBlockFP_run (mV : ℕ) (e : E) (t off : ℕ) (ρ σ : H) :
    (leafBlockFP W R₀ T readers hreaders mat A act couponOutL hsize code hrL X VC V By B eE BaseP slP mV).run
        (e, (t, off, ρ, σ)) =
      EvenProg.placeTemplate (r₀ := r₀) (BaseP.run e + t * (B * V.length)) 0
        ((leafTmplTabP W R₀ T readers hreaders mat A act couponOutL hsize code hrL X VC V By B mV).run
          (slP.run (e, t), ρ)) := by
  simp [leafBlockFP]

end Tables

end SymPlGH.Record.Direct
