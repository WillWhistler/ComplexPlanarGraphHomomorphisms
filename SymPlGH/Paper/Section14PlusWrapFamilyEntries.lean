module

public import SymPlGH.Paper.Section14PlusTableFinal
public import SymPlGH.Paper.Section14PlusC3Programs
public import SymPlGH.Paper.Section14PlusWrapPieces

/-!
# Lemma 14.36 at the table of `D⁺`: the entries of the wraps (Rule 2)

The entries of the wraps (discs of the construction (C2), tag `2`) of the list of the discs of the root with seams are
given entries (Section 14.10, proof of Lemma 14.36, Rule 2): their pieces are those of Rule 2 (`rule2PiecesP`), their
rows are empty, so that the code of a wrap is the table of its shape at its choice.

* `PlusWrapGivenPremises`, `plusWrapGiven_of_premises`: the set `R` of a wrap is the union of its pieces, from
  (14.wrap) at the class of the image of the station, the member `{a_o = a}`, the sets `R` of the wrapped disc at the
  classes and the sets of the classes;
* `plusWrapGivenPremises_of_wrap`: the premises from (14.wrap) with the vanishing depending on the visible class only;
* `plusIsWrapP`, `plusWrapConvP`: the kind test and the conversion of the entries of the wraps;
* `plusWrap_hsomeB`, `plusWrap_hrowB`, `plusWrap_hgivenB`, `plusWrap_hcodeDB`: the facts of the entries of the wraps in
  the form of `plusTable_14_36_at_plus_final`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Summation (FramePiece frameDefBits)

section Generic

variable {n d : ℕ} {Bij Cls : Type} [Fintype Bij] [Fintype Cls]

/-- **The premises of the fact `hgiven` of a wrap** (Rule 2 of the proof of Lemma 14.36), at a domain `dom`, the
nonvanishing `nz` of the value of the wrap, the members `rel` and the indices of the members: the indices are below
`bound`; for the value `ao z` of `a_o`, the class `cl z` of the image of the station under the matching of the string
and the nonvanishing `inz 𝓗` of the wrapped disc at the representative of `𝓗`, the value of the wrap does not vanish
exactly when that of the wrapped disc does not at the class of the image (14.wrap); the member `aoIdx a` is
`{a_o = a}` on the domain, the member `rIdx 𝓗` is the set `R` of the wrapped disc at `𝓗`, and at `a_o z = a` the member
`sIdx a 𝓗` is the set where the class of the image is `𝓗`. -/
def PlusWrapGivenPremises (dom : (Fin n → Fin d) → Prop) (nz : (Fin n → Fin d) → Prop)
    (rel : ℕ → (Fin n → Fin d) → Prop) (aoIdx : Bij → ℕ) (rIdx : Cls → ℕ) (sIdx : Bij → Cls → ℕ) (bound : ℕ) :
    Prop :=
  (∀ a, aoIdx a < bound) ∧ (∀ H, rIdx H < bound) ∧ (∀ a H, sIdx a H < bound) ∧
  ∃ (ao : (Fin n → Fin d) → Bij) (cl : (Fin n → Fin d) → Cls) (inz : Cls → (Fin n → Fin d) → Prop),
    (∀ z, dom z → (nz z ↔ inz (cl z) z)) ∧
    (∀ a z, rel (aoIdx a) z ↔ dom z ∧ ao z = a) ∧
    (∀ H z, rel (rIdx H) z ↔ dom z ∧ inz H z) ∧
    (∀ a H z, ao z = a → (rel (sIdx a H) z ↔ dom z ∧ cl z = H))

/-- **The fact `hgiven` of a wrap from its premises**: the pieces of Rule 2 name members below the bound, and the set
`R` of the wrap is the union of the pieces. -/
theorem plusWrapGiven_of_premises {dom nz : (Fin n → Fin d) → Prop} {rel : ℕ → (Fin n → Fin d) → Prop}
    {aoIdx : Bij → ℕ} {rIdx : Cls → ℕ} {sIdx : Bij → Cls → ℕ} {bound : ℕ}
    (hP : PlusWrapGivenPremises dom nz rel aoIdx rIdx sIdx bound) :
    (∀ pc ∈ rule2Pieces aoIdx rIdx sIdx, pc.1 = [] ∧ ∀ j ∈ pc.2, j < bound) ∧
      ∀ z, (dom z ∧ nz z) ↔ dom z ∧ ∃ pc ∈ rule2Pieces aoIdx rIdx sIdx, ∀ j ∈ pc.2, rel j z := by
  obtain ⟨hba, hbr, hbs, ao, cl, inz, hw, hao, hr, hs⟩ := hP
  refine ⟨fun pc hpc => ?_, fun z => ?_⟩
  · obtain ⟨⟨a, H⟩, -, rfl⟩ := mem_unionPieces.mp hpc
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hba a
    · exact hbr H
    · exact hbs a H
  · constructor
    · rintro ⟨hz, hv⟩
      refine ⟨hz, _, mem_unionPieces.mpr ⟨(ao z, cl z), trivial, rfl⟩, fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact (hao _ z).mpr ⟨hz, rfl⟩
      · exact (hr _ z).mpr ⟨hz, (hw z hz).mp hv⟩
      · exact (hs _ _ z rfl).mpr ⟨hz, rfl⟩
    · rintro ⟨hz, pc, hpc, h⟩
      obtain ⟨⟨a, H⟩, -, rfl⟩ := mem_unionPieces.mp hpc
      have ha := ((hao a z).mp (h _ (by simp))).2
      have hH := ((hr H z).mp (h _ (by simp))).2
      have hc := ((hs a H z ha).mp (h _ (by simp))).2
      exact ⟨hz, (hw z hz).mpr (hc ▸ hH)⟩

/-- **The premises of a wrap from (14.wrap)** (Lemma 14.51): when at every tuple of the domain the value of the wrap
does not vanish exactly when the value of the wrapped disc at the image `λ_z(ω)` of the station does not, and the
vanishing of the wrapped disc depends on the visible class of the station only, the premises hold with the class of
`λ_z(ω)` and the nonvanishing at the representatives. -/
theorem plusWrapGivenPremises_of_wrap {Ω W : Type} [Zero W] {dom : (Fin n → Fin d) → Prop}
    {rel : ℕ → (Fin n → Fin d) → Prop} {aoIdx : Bij → ℕ} {rIdx : Cls → ℕ} {sIdx : Bij → Cls → ℕ} {bound : ℕ}
    (hba : ∀ a, aoIdx a < bound) (hbr : ∀ H, rIdx H < bound) (hbs : ∀ a H, sIdx a H < bound)
    (valD : (Fin n → Fin d) → Prop) (ao : (Fin n → Fin d) → Bij) (lam : (Fin n → Fin d) → Ω → Ω)
    (valNZ : (Fin n → Fin d) → Ω → Prop) (cls : Ω → Cls) (rep : Cls → Ω) (hrep : ∀ H, cls (rep H) = H)
    (hvis : ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ → (valNZ z ω₁ ↔ valNZ z ω₂)) (ω : Ω)
    (hw : ∀ z, dom z → (valD z ↔ valNZ z (lam z ω)))
    (hao : ∀ a z, rel (aoIdx a) z ↔ dom z ∧ ao z = a) (hr : ∀ H z, rel (rIdx H) z ↔ dom z ∧ valNZ z (rep H))
    (hs : ∀ a H z, ao z = a → (rel (sIdx a H) z ↔ dom z ∧ cls (lam z ω) = H)) :
    PlusWrapGivenPremises dom valD rel aoIdx rIdx sIdx bound :=
  ⟨hba, hbr, hbs, ao, fun z => cls (lam z ω), fun H z => valNZ z (rep H),
    fun z hz => (hw z hz).trans (hvis z _ _ (hrep _).symm), hao, hr, hs⟩

end Generic



open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (isA isB : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) SymPlGH.Record.Direct.CompileProg.BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The (plusRunStations' X H.concrete (plusSeamCands X)) of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ (plusRestP X ep)
  (Option (PlusDiscKey X)) (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) r'
  (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ (plusRestP X ep) hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length) hKp hM h12 (hidR X (plusHidR X x₀)) (fun x => (plusNkP X ep isA c1KeyP).run x))

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r']
  (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count)
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
      ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝


variable (convP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
    (foldDiscEntryBits Sh.count))
  (s₀z : Fin Sh.count) (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

/-- The conversion of the entry at `t` of the list of the discs of the root with seams. -/
local notation "𝐄𝐧" x:max t:max ht:max => convP.run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x)

/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (convA convB convC : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count) 𝐈𝐁 (foldDiscEntryBits Sh.count))

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    𝐎)) × Input D)

variable {N Dn : ℕ} (arrP : Program (Input D × ℕ) (ArrBItems (plusDataAt X (routeTyping X) (concExtra X)).R.letters N Dn)
    (prodBitEncoding (InputBits D) NB) (arrItemsBits (plusDataAt X (routeTyping X) (concExtra X)).R.letters N Dn))
  {nb : ℕ} (bankP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (Fin r' → Fin nb) 𝐈𝐁 (finTypeBits (Fin r' → Fin nb)))
  {Ex : Type} [Fintype Ex] [DecidableEq Ex]
  (exP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) Ex 𝐈𝐁
    (finTypeBits Ex))
  (topP : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
  (brep : Fin nb → (plusML X (routeTyping X) (concExtra X)).LMat)
  (itemsF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → List (C1RItem (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
      (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X (routeTyping X) (concExtra X)).blocks))
  (tailF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → C1RTail (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
      (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (baseP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) ℕ 𝐈𝐁 NB)
  (lP : Program (ℕ × ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)) ℕ
    (prodBitEncoding NB 𝐈𝐁) NB)
  (shA : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin Sh.count)


/-! ## The kind test and the conversion of the wraps -/

open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D

/-- **The kind test of the wraps**: the tag of the construction of the entry is `2`. -/
def plusIsWrapP : Program 𝐈𝐧 Bool 𝐈𝐁 SymPlGH.Record.Direct.CompileProg.BB :=
  isNatProgram (plusC3TagP X) 2

theorem plusIsWrapP_run (t : ℕ) (e : DiscEntry (plusDataAt X (routeTyping X) (concExtra X))) (ω : 𝐎) (x : Input D) :
    (plusIsWrapP X).run ((t, (e, ω)), x) = true ↔ e.1 = 2 := by
  simp only [plusIsWrapP, isNatProgram_run, plusC3TagP_run]
  exact ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

variable {cS : ℕ} {Bij Cls : Type} [Fintype Bij] [Fintype Cls]
  (shBP : Program 𝐈𝐧 (Fin cS) 𝐈𝐁 (finBitEncoding cS))
  (aoIdxP : Program (𝐈𝐧 × Bij) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits Bij)) NB)
  (rIdxP : Program (𝐈𝐧 × Cls) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits Cls)) NB)
  (sIdxP : Program (𝐈𝐧 × (Bij × Cls)) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits (Bij × Cls))) NB)

/-- **The conversion of the entries of the wraps**: the shape printed by `shBP`, no members of choices, no rows, and
the pieces of Rule 2 with the indices printed by `aoIdxP`, `rIdxP`, `sIdxP`. -/
def plusWrapConvP : Program 𝐈𝐧 (FoldDiscEntry cS) 𝐈𝐁 (foldDiscEntryBits cS) :=
  plusConvP X shBP (constant 𝐈𝐁 NB 0) (constant 𝐈𝐁 (listBitEncoding (listBitEncoding NB)) [])
    (rule2PiecesP aoIdxP rIdxP sIdxP)

theorem plusWrapConvP_run (i : 𝐈𝐧) :
    (plusWrapConvP X shBP aoIdxP rIdxP sIdxP).run i = (shBP.run i, 0, [],
      some (rule2Pieces (fun a => aoIdxP.run (i, a)) (fun H => rIdxP.run (i, H))
        (fun a H => sIdxP.run (i, (a, H))))) := by
  rw [plusWrapConvP, plusConvP_run, constant_run, constant_run, rule2PiecesP_run]

/-- The conversion of a wrap has no rows. -/
theorem plusWrapConvP_row (i : 𝐈𝐧) (v : ℕ) : ((plusWrapConvP X shBP aoIdxP rIdxP sIdxP).run i).row v = [] := by
  rw [plusWrapConvP_run]
  simp [FoldDiscEntry.row]

/-! ## The facts of the entries of the wraps -/

/-- **The fact `hsomeB`**: the conversion of a wrap prints pieces. -/
theorem plusWrap_hsomeB (isA isB : Program 𝐈𝐧 Bool 𝐈𝐁 SymPlGH.Record.Direct.CompileProg.BB) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
        ∃ pcs, ((plusWrapConvP X shBP aoIdxP rIdxP sIdxP).run (𝐈 x t ht)).2.2.2 = some pcs := by
  intro x r root _ t ht _ _
  rw [plusWrapConvP_run]
  exact ⟨_, rfl⟩

/-- **The fact `hrowB`**: the rows of a wrap name no entries. -/
theorem plusWrap_hrowB (isA isB : Program 𝐈𝐧 Bool 𝐈𝐁 SymPlGH.Record.Direct.CompileProg.BB) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
        ∀ (v : ℕ), ∀ p ∈ ((plusWrapConvP X shBP aoIdxP rIdxP sIdxP).run (𝐈 x t ht)).row v, p < t := by
  intro x r root _ t ht _ _ v p hp
  rw [plusWrapConvP_row] at hp
  cases hp

set_option maxHeartbeats 4000000 in
/-- **The fact `hgivenB`** (Rule 2 of the proof of Lemma 14.36) from the premises of the wraps at every entry of a
wrap (`PlusWrapGivenPremises` at the domain of the fold, the nonvanishing of the value of the entry, the members of
the layout and the indices printed by `aoIdxP`, `rIdxP`, `sIdxP`, below the index of the set `R` of the entry). -/
theorem plusWrap_hgivenB (isA isB : Program 𝐈𝐧 Bool 𝐈𝐁 SymPlGH.Record.Direct.CompileProg.BB)
    (hWB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
        (fun a => aoIdxP.run (𝐈 x t ht, a)) (fun Hc => rIdxP.run (𝐈 x t ht, Hc))
        (fun a Hc => sIdxP.run (𝐈 x t ht, (a, Hc))) (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t)) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ pcs, ((plusWrapConvP X shBP aoIdxP rIdxP sIdxP).run (𝐈 x t ht)).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z := by
  intro x r root h t ht ha hb ih pcs hp
  rw [plusWrapConvP_run] at hp
  cases hp
  exact plusWrapGiven_of_premises (hWB x r root h t ht ha hb ih)

variable (shW : Program 𝐈𝐧 (Fin Sh.count) 𝐈𝐁 (finBitEncoding Sh.count))

set_option maxHeartbeats 4000000 in
/-- **The code of the entry of a wrap** is the table of its shape at its choice at the empty list of codes: the entry
at `t` is the conversion of the wrap, whose rows are empty. -/
theorem plusWrap_code_eq
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA (plusWrapConvP X shW aoIdxP rIdxP sIdxP) convC)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (ha : isA.run (𝐈 x t ht) = false) (hb : isB.run (𝐈 x t ht) = true) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    𝐂𝐝 x t z = out (shW.run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z)) [] := by
  have hlen : ((plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP)).run x).length =
      (plusRunList' X H.concrete (plusSeamCands X) x).length :=
    plusRunFoldP_length' X H.concrete (plusSeamCands X) s₀z _ (fun x r root h => by
      rw [plusEntsP_run, List.length_mapIdx, he x r root h, List.length_map]) x
  have hlt : t < (entsP.run x).length := by rw [hents, hlen]; exact ht
  have hget : (entsP.run x)[t] = (plusWrapConvP X shW aoIdxP rIdxP sIdxP).run (𝐈 x t ht) := by
    subst hents hconv
    simp only [plusRunFoldP_some X H.concrete s₀z _ h, plusEntsP_run, List.getElem_mapIdx, he x r root h,
      List.getElem_map, plusKindSelP_run, ha, hb, Bool.false_eq_true, ite_true, ite_false]
  have hGt : t < ((plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP)
      (topC := topC) (s₀ := s₀) (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))).run x).length := by
    rw [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run, List.length_append]
    omega
  have hG : ((plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP)
      (topC := topC) (s₀ := s₀) (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))).run x)[t] = (entsP.run x)[t] := by
    simp only [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run]
    exact List.getElem_append_left hlt
  unfold plusDirCodes
  rw [codeList_step Sh _ chooseP out x (List.ofFn z) hGt (by
    rw [hG, hget, plusWrapConvP_row]
    intro p hp
    cases hp)]
  rw [hG, hget, plusWrapConvP_row, List.map_nil, plusWrapConvP_run]

set_option maxHeartbeats 4000000 in
/-- **The fact `hcodeDB`** (Lemma 14.36, the codes of the wraps): from the premise that at every entry of a wrap, at a
tuple of the domain with a nonzero value, the value is a nonzero multiple of the direction of the table of the shape
of the wrap at its choice at the empty list, and the top part of that code is the top of the key. -/
theorem plusWrap_hcodeDB
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA (plusWrapConvP X shW aoIdxP rIdxP sIdxP) convC)
    (topPart : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (hQdef : ∀ x t z, Q x t z ↔ topPart (𝐂𝐝 x t z) = keyTop x t z)
    (hWC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧
          𝐕 x t z = c • dir (out (shW.run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z)) [])) ∧
        topPart (out (shW.run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z)) []) = keyTop x t z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ Q x t z := by
  intro x r root h t ht ha hb ih z hz hv
  have hcode := plusWrap_code_eq (he := he) (hents := hents) (hconv := hconv) (h := h) (ht := ht) (ha := ha) (hb := hb)
    (z := z)
  obtain ⟨⟨c, hc, hval⟩, htop⟩ := hWC x r root h t ht ha hb ih z hz hv
  exact ⟨⟨c, hc, by rw [hcode]; exact hval⟩, (hQdef x t z).mpr (by rw [hcode]; exact htop)⟩

end SymPlGH.Paper.Section14Record
