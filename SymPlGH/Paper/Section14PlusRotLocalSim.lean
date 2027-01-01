module

public import SymPlGH.Paper.Section14PlusPartialTerm
public import SymPlGH.Paper.Section14PlusRotLeaves
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Paper.Section14PlusInclusionAdjNatural

/-!
# The map of a rotated form in the expansion and in the disc of its root: the summed terms of its parts
# (Lemma 14.36, with Lemmas 14.43 and 14.46)

* `plusPartTerm`: the summed term of the expansion at prescribed codes, at a right lift;
* `transPattern`, `transCodes`: the transport of a current past a port with a reader of the current before it,
  `(1_Y ⊗ read M) ; T ; (read M' ⊗ 1_Y)`, and its codes at the two readers;
* `CapCarries`: the name carried across a cap, from a reader of `N` before the cap to a reader of `N^∨`;
* `plusPartTerm_inclusion_one`, `plusPartTerm_inclusionAdj_one`: the inclusion of a bank wire and its adjoint with the
  list `1` prescribed are free.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The summed term of the expansion** at prescribed codes, at a right lift: the terms with lifts of the lifted
record of the expansion (`plusRecord`), summed over the labellings carrying the codes. -/
abbrev plusPartTerm (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : Expr (plusRD X R ex).signature u v) (c : ℕ → Option (Fin (textLabelCount (plusTDatum X R ex)))) :=
  partTerm (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex)
    ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋).dim (𝐓𝐋).σ ((𝐓𝐋).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) 𝐟 𝐜) (twistedResolution (plusTDatum X R ex) (plusTwist X R ex))
    ((𝐓𝐋).liftedReader 𝐫𝐝 𝐡𝐫) ρ e c

/-- The datum letter of a letter. -/
local notation "𝐥" => plusLo X R ex

theorem transPattern_words (Y : Word) (M : ℕ) : Y.map 𝐥 ++ [𝐥 (M, false)] = (Y ++ [(M, false)]).map 𝐥 := by
  simp

/-- **The transport read after a reader of the current** (`PlusCatalogue.transB` after a reader of `M`):
`(1_Y ⊗ read M) ; T ; (read M' ⊗ 1_Y)`, with `T` an expansion of the transport table from `Y M` to `M' Y`. -/
def transPattern (Y : Word) (M M' : ℕ)
    (tbl : Expr (plusRD X R ex).signature ((Y ++ [(M, false)]).map 𝐥) (((M', false) :: Y).map 𝐥)) :
    Expr (plusRD X R ex).signature (Y.map 𝐥 ++ [𝐥 (M, false)]) ([𝐥 (M', false)] ++ Y.map 𝐥) :=
  Expr.comp (castTarget (transPattern_words X R ex Y M) (Expr.tensor (Expr.id (Y.map 𝐥)) (Expr.read (𝐥 (M, false)))))
    (Expr.comp tbl (Expr.tensor (Expr.read (𝐥 (M', false))) (Expr.id (Y.map 𝐥))))

/-- The coordinate of the slot of the reader of `M` in `transPattern`. -/
def transInSlot : ℕ := 4

/-- The coordinate of the slot of the reader of `M'` in `transPattern`. -/
def transOutSlot {u v : List (Fin (plusRD X R ex).letters)} (tbl : Expr (plusRD X R ex).signature u v) : ℕ :=
  8 + Expr.arity tbl

/-- The codes of `transPattern`: the slot `i` at the reader of `M`, and the slot `o` (or nothing) at the reader of
`M'`. -/
def transCodes {u v : List (Fin (plusRD X R ex).letters)} (tbl : Expr (plusRD X R ex).signature u v)
    (a a' : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a))
    (o : Option (Fin ((plusRD X R ex).readerCount a'))) :
    ℕ → Option (Fin (textLabelCount (plusTDatum X R ex))) :=
  fun j => if j = transInSlot then some (Expr.readerLetter (plusReaders_le X R ex) i)
    else if j = transOutSlot X R ex tbl then o.map (Expr.readerLetter (plusReaders_le X R ex)) else none

/-! ## A reader across a cap -/

theorem capPattern_wordsT (N : ℕ) :
    [𝐥 (N, true)] ++ [𝐥 (N, false)] = (WordNode.dualWord [(N, false)] ++ [(N, false)]).map 𝐥 := by
  simp [WordNode.dualWord, dualLetter]

/-- **A reader before a cap on the letter**: `(1 ⊗ read N) ; cap`, with the cap of the expansion of the letter
`(N, false)` against its dual. -/
def capPatternT (N : ℕ)
    (capE : Expr (plusRD X R ex).signature ((WordNode.dualWord [(N, false)] ++ [(N, false)]).map 𝐥) []) :
    Expr (plusRD X R ex).signature ([𝐥 (N, true)] ++ [𝐥 (N, false)]) [] :=
  Expr.comp (castTarget (capPattern_wordsT X R ex N) (Expr.tensor (Expr.id [𝐥 (N, true)]) (Expr.read (𝐥 (N, false)))))
    capE

/-- **A reader before a cap on the dual letter**: `(read N^∨ ⊗ 1) ; cap`. -/
def capPatternD (N : ℕ)
    (capE : Expr (plusRD X R ex).signature ((WordNode.dualWord [(N, false)] ++ [(N, false)]).map 𝐥) []) :
    Expr (plusRD X R ex).signature ([𝐥 (N, true)] ++ [𝐥 (N, false)]) [] :=
  Expr.comp (castTarget (capPattern_wordsT X R ex N) (Expr.tensor (Expr.read (𝐥 (N, true))) (Expr.id [𝐥 (N, false)])))
    capE

/-- The codes of `capPatternT`: the slot `j` at its reader (the coordinate `4`). -/
def capCodesT (a : Fin (plusRD X R ex).letters) (j : Fin ((plusRD X R ex).readerCount a)) :
    ℕ → Option (Fin (textLabelCount (plusTDatum X R ex))) :=
  fun c => if c = 4 then some (Expr.readerLetter (plusReaders_le X R ex) j) else none

/-- The codes of `capPatternD`: the slot `j` at its reader (the coordinate `3`). -/
def capCodesD (a : Fin (plusRD X R ex).letters) (j : Fin ((plusRD X R ex).readerCount a)) :
    ℕ → Option (Fin (textLabelCount (plusTDatum X R ex))) :=
  fun c => if c = 3 then some (Expr.readerLetter (plusReaders_le X R ex) j) else none

/-- **The name is carried across a cap** (Lemmas 13.23, 14.23 and 14.46): for every bank current `N`, at every expansion
of the cap of `(N, false)` against its dual there is a bijection `σ` of the readers of `N` onto
those of `N^∨` such that the summed term with the slot `j` at a reader of `N` before the cap is the summed term with the
slot `σ j` at a reader of `N^∨` before the cap. The readers of the two orientations make the genuine cups diagonal. -/
def CapCarries : Prop :=
  ∀ (N : ℕ), N ∈ (routeLetters X).bankLetterList →
    ∀ (capE : Expr (plusRD X R ex).signature ((WordNode.dualWord [(N, false)] ++ [(N, false)]).map 𝐥) []),
      (plusX X R ex).cap [(N, false)] = some capE →
      ∃ σ : Fin ((plusRD X R ex).readerCount (𝐥 (N, false))) ≃ Fin ((plusRD X R ex).readerCount (𝐥 (N, true))),
        ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) j, plusPartTerm X R ex ρ (capPatternT X R ex N capE) (capCodesT X R ex (𝐥 (N, false)) j) =
            plusPartTerm X R ex ρ (capPatternD X R ex N capE) (capCodesD X R ex (𝐥 (N, true)) (σ j))

/-! ## The inclusions at the list `1` are free -/

section Inclusions

open SymPlGH.Paper.Section14RecordKit

variable (B : KitBlocks X) (V : KitBanks B)

/-- **The inclusion of a bank wire with the list `1` is free**. -/
theorem plusPartTerm_inclusion_one (ρ : Equiv.Perm (ClassVariant D DL DR C)) (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusion s (b, false) = some k) :
    plusPartTerm X (routeTyping X) (kitExtra X B V) ρ (Expr.coupon k)
        (fun j => if j = 0 then some (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1) else none) =
      plusPartTerm X (routeTyping X) (kitExtra X B V) ρ (Expr.coupon k) (fun _ => none) :=
  partTerm_coupon_eq_free _ _ _ _ _ _ _ _ _ ρ k 1 fun g hg => plusInclusion_liftTerm_eq_zero X B V s b h _ _ ρ g hg

/-- **The adjoint of the inclusion of a bank wire with the list `1` is free.** -/
theorem plusPartTerm_inclusionAdj_one (ρ : Equiv.Perm (ClassVariant D DL DR C)) (s : Bool) (b : ℕ)
    {k₀ : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h₀ : (plusCatalogue X B V).inclusion s (b, false) = some k₀)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusionAdj s (b, false) = some k) :
    plusPartTerm X (routeTyping X) (kitExtra X B V) ρ (Expr.coupon k)
        (fun j => if j = 0 then some (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1) else none) =
      plusPartTerm X (routeTyping X) (kitExtra X B V) ρ (Expr.coupon k) (fun _ => none) :=
  partTerm_coupon_eq_free _ _ _ _ _ _ _ _ _ ρ k 1 fun g hg => plusInclusionAdj_liftTerm_eq_zero X B V s b h₀ h _ _ ρ g hg

end Inclusions

end SymPlGH.Paper.Section14Record
