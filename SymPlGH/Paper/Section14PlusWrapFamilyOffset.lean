module

public import SymPlGH.Paper.Section14PlusWrapFamilyKeys
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerGeom
public import SymPlGH.Paper.Section14PlusDiscCOffFam

/-!
# Lemma 14.36 at the table of `D⁺`: the offset of a wrap and the matching at its station

At an entry of a wrap whose key is the occurrence of a node `Y` of the diagram, the offset `ς` at which the pieces of
Rule 2 read the class of the image of the station `ω = (ρ, c)` of the entry is the offset of the node `Y` on its dual
side, `ς = π_Y ρ` (`π_Y` the permutation of the node): the offset printed by `plusWrapOffP` (the program of the offsets
to the dual side at the node of the key and the lift of the station, `plusWrapOffP_run`). The inverse of the matching of
`Y` at `ς` then carries `ω` to a station of `ς`, at every tuple:

* `StringReach.StringMatch.m_eq_matchOf`: the matchings of a data of the strings are those computed along the program;
* `StringReach.StringMatch.station_symm`: the inverse of the matching of a node takes the stations of its left end to
  those of its right end (Lemma 14.48);
* `plusFAt_station_symm`, `plusFAt_station_offD`: at the data of the strings of `D⁺` at an input, the inverse of the
  matching of a node at its offset on the dual side carries every reached pair at the lift `ρ` to a station;
* `plusWrap_hω`: **the matching at the station of an entry** (the premise `hω` of `plusWrap_givenPremises_at`), at the
  offset printed by `plusWrapOffP`, at every entry whose key is at the node `Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct (unpairProgram unpairProgram_run)

attribute [local instance] Classical.propDecidable

/-! ## The matchings of a data of the strings -/

section Generic

variable {Dg : RibbonDiagram} {Z Ω K G Nm Off : Type*} [Group G] [SMul G Nm] {F : StringReach Dg Z Ω K G Nm Off}

/-- **The matchings of a data of the strings are those computed along the program**, with matchings of the letters
`lmP` that are those of the data. -/
theorem StringReach.StringMatch.m_eq_matchOf (S : F.StringMatch) (lmP : ℕ → Nm → Off → Equiv.Perm Ω)
    (hlm : ∀ Y x ς ω, F.lm Y x ς ω = lmP Y x ς ω) :
    ∀ Y a z ς, S.m Y a z ς = matchOf F lmP Y a z ς := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro a z ς
  refine Equiv.ext fun ω => ?_
  rw [matchOf_eq]
  cases hY : Dg.progNode Y with
  | leaf =>
      simp only
      rw [S.leaf Y a z ς hY ω, hlm]
  | empty =>
      rw [S.empty Y a z ς hY ω]
      rfl
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [hl, and_self, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [S.cat Y Y₁ Y₂ a z ς hY hl.1 hl.2 ω, ih Y₁ hl.1, ih Y₂ hl.2]
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          simp only [hd1, lt_irrefl, and_false, true_and, ↓reduceDIte]
          rw [S.deco Y Y₁ a z ς hY hd1 ω, ih Y₁ hd1]
        · simp only [hl, hd, ↓reduceDIte]
          rw [S.catLate Y Y₁ Y₂ a z ς hY hl hd ω]
          rfl
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · simp only [hl, ↓reduceDIte]
        rw [S.dual Y Y₁ a z ς hY hl ω, ih Y₁ hl]
        rfl
      · simp only [hl, ↓reduceDIte]
        rw [S.dualLate Y Y₁ a z ς hY hl ω]
        rfl

/-- **The inverse of the matching of a node takes the stations of its left end to those of its right end** (Lemma
14.48), for the matchings of a data of the strings whose offsets and letters satisfy the laws. -/
theorem StringReach.StringMatch.station_symm (S : F.StringMatch) {lmP : ℕ → Nm → Off → Equiv.Perm Ω}
    (hO : OffLaws F) (hL : LetterLaws F lmP) (hlm : ∀ Y x ς ω, F.lm Y x ς ω = lmP Y x ς ω) :
    ∀ Y a z ς ω, F.station (F.offR Y ς) ω → F.station ς ((S.m Y a z ς).symm ω) := by
  intro Y a z ς ω h
  rw [S.m_eq_matchOf lmP hlm]
  exact (matchOf_laws hO hL Y).2.1 a z ς ω h

/-- **The matching of a node takes the stations of its right end to those of its left end** (Lemma 14.48), for the
matchings of a data of the strings whose offsets and letters satisfy the laws. -/
theorem StringReach.StringMatch.station_fwd (S : F.StringMatch) {lmP : ℕ → Nm → Off → Equiv.Perm Ω}
    (hO : OffLaws F) (hL : LetterLaws F lmP) (hlm : ∀ Y x ς ω, F.lm Y x ς ω = lmP Y x ς ω) :
    ∀ Y a z ς ω, F.station ς ω → F.station (F.offR Y ς) (S.m Y a z ς ω) := by
  intro Y a z ς ω h
  rw [S.m_eq_matchOf lmP hlm]
  exact (matchOf_laws hO hL Y).1 a z ς ω h

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The Morita lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The summands: pairs of a lift and a block. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The entries of the list of the discs. -/
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

/-! ## The inverse matchings at the data of the strings of an input -/

section Strings

variable (words : List GroupWordNode)

/-- The data of the strings at an input and a closed text. -/
local notation "𝐅" x:max o:max => plusFAt X S Cp₀ finite hcoupon words x o

/-- **At the data of the strings of `D⁺` at an input, the inverse of the matching of a node takes the stations of its
left end to those of its right end**, for every matching of the data. -/
theorem plusFAt_station_symm (x : Input D) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (Mch : (𝐅 x o).StringMatch) (Y : ℕ) (a : plusGL X
      (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)) (z : Fin (plusTextArity X o) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (ς : 𝐎𝐟) (ω : 𝐎),
      (𝐅 x o).station ((𝐅 x o).offR Y ς) ω → (𝐅 x o).station ς ((Mch.m Y a z ς).symm ω)
  | none, Mch, Y, a, z, ς, ω, h =>
      Mch.station_symm (visOffLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _) (visLetterLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (fun _ _ _ _ => rfl) Y a z ς ω h
  | some ⟨r, t⟩, Mch, Y, a, z, ς, ω, h => by
      revert Mch h
      rw [plusFAt_some]
      unfold plusFSome
      by_cases hpos : PlusPosAt X r t words
      · rw [dite_eq_left hpos]
        intro Mch h
        exact Mch.station_symm (visOffLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _) (visLetterLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun _ _ _ _ => rfl) Y a z ς ω h
      · rw [dite_eq_right hpos]
        intro Mch h
        exact Mch.station_symm (visOffLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _) (visLetterLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun _ _ _ _ => rfl) Y a z ς ω h

/-- **The inverse of the matching of a node at its offset on the dual side carries every reached pair at the lift `ρ`
to a station**: at the data of the strings of `D⁺` at an input, for a pair `ω` reached at its lift, the image of `ω`
under the inverse of the matching of `Y` at the offset `π_Y ω.1` is a station of that offset. -/
theorem plusFAt_station_offD (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (Mch : (𝐅 x o).StringMatch) (Y : ℕ)
    (a : plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
    (z : Fin (plusTextArity X o) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (ω : 𝐎)
    (hω : (𝐓𝐋𝐔).Reached (𝐌) ω.1 ω.2) :
    (𝐅 x o).station ((𝐅 x o).offD Y ω.1) ((Mch.m Y a z ((𝐅 x o).offD Y ω.1)).symm ω) := by
  refine plusFAt_station_symm X S Cp₀ finite hcoupon words x o Mch Y a z _ ω ?_
  rw [plusFAt_offR, plusFAt_offD, plusFAt_station]
  exact ⟨(inv_mul_cancel_left _ _).symm, hω⟩

/-- **At the data of the strings of `D⁺` at an input, the matching of a node takes the stations of its right end to
those of its left end**, for every matching of the data. -/
theorem plusFAt_station_fwd (x : Input D) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (Mch : (𝐅 x o).StringMatch) (Y : ℕ) (a : plusGL X
      (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)) (z : Fin (plusTextArity X o) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (ς : 𝐎𝐟) (ω : 𝐎),
      (𝐅 x o).station ς ω → (𝐅 x o).station ((𝐅 x o).offR Y ς) (Mch.m Y a z ς ω)
  | none, Mch, Y, a, z, ς, ω, h =>
      Mch.station_fwd (visOffLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _) (visLetterLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (fun _ _ _ _ => rfl) Y a z ς ω h
  | some ⟨r, t⟩, Mch, Y, a, z, ς, ω, h => by
      revert Mch h
      rw [plusFAt_some]
      unfold plusFSome
      by_cases hpos : PlusPosAt X r t words
      · rw [dite_eq_left hpos]
        intro Mch h
        exact Mch.station_fwd (visOffLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _) (visLetterLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun _ _ _ _ => rfl) Y a z ς ω h
      · rw [dite_eq_right hpos]
        intro Mch h
        exact Mch.station_fwd (visOffLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _) (visLetterLaws _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun _ _ _ _ => rfl) Y a z ς ω h

end Strings

/-! ## The offset of the entry -/

/-- The lift of the station of the entry, as a program. -/
def plusWrapRhoP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟) :=
  (ofFiniteDomain (finTypeBits 𝐎) (finTypeBits 𝐎𝐟) Prod.fst).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

theorem plusWrapRhoP_run (i : 𝐈𝐧) : (plusWrapRhoP X).run i = i.1.2.2.1 := by
  simp only [plusWrapRhoP, Program.comp_run, ofFiniteDomain_run, projectFirst_run, projectSecond_run]

/-- **The offset of the entry of a wrap**, as a program: the offset on the dual side of the node of the key of the
entry (`plusOffDP`) at the lift of its station, `π_Y ρ`. -/
def plusWrapOffP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟) :=
  (plusOffDP X S).comp (((projectSecond _ _).fanout (plusWrapNodeP X)).fanout (plusWrapRhoP X))

/-- **The offset printed by `plusWrapOffP`** is the permutation of the node of the key times the lift of the station. -/
theorem plusWrapOffP_run (i : 𝐈𝐧) :
    (plusWrapOffP X S).run i = nodePerm (T := 𝐓𝐋) (plusDgAt X (plusFoldText X S i.2)) (𝐥𝐭 i.2)
      (i.1.2.1.2.2.2.2.getD (0, [], 0)).1 * i.1.2.2.1 := by
  simp only [plusWrapOffP, Program.comp_run, Program.fanout_run, projectSecond_run, plusWrapNodeP_run,
    plusWrapRhoP_run]
  exact offDP_run (𝐓𝐋).σ (plusNodesDP X S) (plusLineLetterP X S (plusOldLetter X)) (T := 𝐓𝐋) rfl
    (fun x => plusDgAt X (plusFoldText X S x)) 𝐥𝐭 (fun x => plusNodesDP_at X S x _ rfl)
    (plusLineLetterP_run X S (plusOldLetter X)) i.2 _ _

/-- The offset printed by `plusWrapOffP` is the offset of the data of the strings on the dual side of the node of the
key, at the lift of the station. -/
theorem plusWrapOffP_eq (words : List GroupWordNode) (i : 𝐈𝐧) :
    (plusWrapOffP X S).run i = (plusFAt X S Cp₀ finite hcoupon words i.2 (plusFoldText X S i.2)).offD
      (i.1.2.1.2.2.2.2.getD (0, [], 0)).1 i.1.2.2.1 := by
  rw [plusWrapOffP_run, plusFAt_offD]

/-! ## The matching at the station of an entry -/

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X S (plusSeamCands X) x
  ((plusRunList' X S (plusSeamCands X) x)[t]'ht)), x) : 𝐈𝐧)

/-- **The station of every entry of the list of the discs of the root with seams is reached at its lift.** -/
theorem plusRunList'_reached {x : Input D} {t : ℕ} (ht : t < (plusRunList' X S (plusSeamCands X) x).length) :
    (𝐓𝐋𝐔).Reached (𝐌) ((plusRunList' X S (plusSeamCands X) x)[t]).2.2.1
      ((plusRunList' X S (plusSeamCands X) x)[t]).2.2.2 := by
  have hm : (((plusRunList' X S (plusSeamCands X) x)[t]).1, ((plusRunList' X S (plusSeamCands X) x)[t]).2.1,
      ((plusRunList' X S (plusSeamCands X) x)[t]).2.2) ∈ plusRunList' X S (plusSeamCands X) x :=
    List.getElem_mem ht
  exact ((mem_reachedAt _ _).mp (mem_plusDiscList.mp hm).2).2

set_option maxHeartbeats 4000000 in
/-- **The matching at the station of an entry** (the premise `hω` of `plusWrap_givenPremises_at`): at an entry `t`
whose key is at the node `Y` of the diagram, at every tuple and for every bijection `g`, the inverse of the matching
of `Y` with the names `g` at the offset printed by `plusWrapOffP` carries the station `ω` of the entry to a station of
that offset. -/
theorem plusWrap_hω (words : List GroupWordNode) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X S (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x
      ((plusRunList' X S (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (g : plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
    (z : Fin (plusFoldArity X S x) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) :
    (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station ((plusWrapOffP X S).run (𝐈 x t ht))
      (((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).m Yn g z
        ((plusWrapOffP X S).run (𝐈 x t ht))).symm ((plusRunList' X S (plusSeamCands X) x)[t]).2.2) := by
  have he : (plusWrapOffP X S).run (𝐈 x t ht) = (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).offD Yn
      ((plusRunList' X S (plusSeamCands X) x)[t]).2.2.1 := by
    rw [plusWrapOffP_eq X S Cp₀ finite hcoupon words]
    simp only [hkey, Option.getD_some]
    rfl
  rw [he]
  exact plusFAt_station_offD X S Cp₀ finite hcoupon words x _ _ Yn g z _ (plusRunList'_reached X S ht)

/-! ## The offset of the wrapped disc -/

/-- The untyped letters of the string of a wrap. -/
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf

/-- **The reversed word of the duals of a string has the inverse permutation.** -/
theorem plusWordPerm_dualStr (r : Record) (Y : List Letter) :
    wordPerm (𝐓𝐋𝐔).σ ((dualStr (plusKinds (concreteCat X) r.program) Y).map 𝐥𝐗) =
      (wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗))⁻¹ := by
  induction Y with
  | nil => simp [dualStr]
  | cons a Y ih =>
      have e : (dualStr (plusKinds (concreteCat X) r.program) (a :: Y)).map 𝐥𝐗 =
          (dualStr (plusKinds (concreteCat X) r.program) Y).map 𝐥𝐗 ++ [plusLo X (routeTyping X) (concExtra X) (dualLetter a)] := by
        simp only [dualStr, List.map_cons, List.reverse_cons, List.map_append]
        rfl
      rw [e, wordPerm_append, ih]
      simp only [wordPerm, List.map_cons, one_mul, mul_inv_rev]
      rw [show (𝐓𝐋𝐔).σ (plusLo X (routeTyping X) (concExtra X) (dualLetter a)) =
        ((𝐓𝐋𝐔).σ (𝐥𝐗 a))⁻¹ from plusWord_hmate X (routeTyping X) (concExtra X) a]

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x:max => plusRunList' X S (plusSeamCands X) x

set_option maxHeartbeats 4000000 in
/-- **The offset of the wrapped disc** (the proof of Lemma 14.36, the offsets of the discs): at an entry `t` of a
closed record of the run that is a wrap by the string `Y`, the right offset of the position of the wrapped disc is the
permutation of the string times the lift of the station of the entry. -/
theorem plusWrap_innerOffset {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d) :
    pathOffset (plusRunStepLift' X S (plusSeamCands X) x) (((𝐋' x)[t]).2.1 ++ wrapSteps) =
      wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗) * ((𝐋' x)[t]).2.2.1 := by
  have hmem : (((𝐋' x)[t]).1, ((𝐋' x)[t]).2.1, ((𝐋' x)[t]).2.2) ∈ 𝐋' x := List.getElem_mem ht
  have hm := (mem_plusDiscList.mp hmem).1
  have hs := Disc.family_sub_term (plusKinds (concreteCat X) r.program) _ _
    (mem_family_of_mem_discPruned _ _ _ hm)
  rw [hk] at hs
  have hstep : plusRunStepLift' X S (plusSeamCands X) x = plusRootStepLift X r
      ((plusRunDisc' X S (plusSeamCands X) x).term (plusKinds (concreteCat X) r.program)) := by
    simp only [plusRunStepLift', h]
  have hρ := (plusKey_reached_offset X (plusRunStepLift' X S (plusSeamCands X) x) hmem).2
  rw [hstep] at hρ ⊢
  rw [pathOffset_wrap_inner _ _ _ _ hs, ← hρ]
  simp only [leftLift]
  rw [plusWordPerm_dualStr X r Y, inv_inv]


/-! ## The classes at the offset of the wrapped disc -/

/-- **The offset of the entry of a wrap whose string is read along the dual of its node**, as a program: the offset
on the right of the node of the key of the entry (`plusOffRP`) at the lift of its station, `π_Y⁻¹ ρ`. -/
def plusWrapOffRP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟) :=
  (plusOffRP X S).comp (((projectSecond _ _).fanout (plusWrapNodeP X)).fanout (plusWrapRhoP X))

/-- **The offset printed by `plusWrapOffRP`** is the inverse of the permutation of the node of the key times the lift
of the station. -/
theorem plusWrapOffRP_run (i : 𝐈𝐧) :
    (plusWrapOffRP X S).run i = (nodePerm (T := 𝐓𝐋) (plusDgAt X (plusFoldText X S i.2)) (𝐥𝐭 i.2)
      (i.1.2.1.2.2.2.2.getD (0, [], 0)).1)⁻¹ * i.1.2.2.1 := by
  simp only [plusWrapOffRP, Program.comp_run, Program.fanout_run, projectSecond_run, plusWrapNodeP_run,
    plusWrapRhoP_run]
  exact offRP_run (𝐓𝐋).σ (plusNodesDP X S) (plusLineLetterP X S (plusOldLetter X)) (T := 𝐓𝐋) rfl
    (fun x => plusDgAt X (plusFoldText X S x)) 𝐥𝐭 (fun x => plusNodesDP_at X S x _ rfl)
    (plusLineLetterP_run X S (plusOldLetter X)) i.2 _ _

/-- The offset printed by `plusWrapOffRP` is the offset of the data of the strings on the right of the node of the
key, at the lift of the station. -/
theorem plusWrapOffRP_eq (words : List GroupWordNode) (i : 𝐈𝐧) :
    (plusWrapOffRP X S).run i = (plusFAt X S Cp₀ finite hcoupon words i.2 (plusFoldText X S i.2)).offR
      (i.1.2.1.2.2.2.2.getD (0, [], 0)).1 i.1.2.2.1 := by
  rw [plusWrapOffRP_run, plusFAt_offR]

/-- **The representative of the class of a station of an offset is a reached pair at the offset.** -/
theorem plusWrap_rep_mem_reachedAt (words : List GroupWordNode) (x : Input D) {ς : 𝐎𝐟} {q : 𝐎}
    (hq : (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station ς q) :
    plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X q) ∈ reachedAt (𝐓𝐋𝐔) (𝐌) ς := by
  have h := ((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).rep ς q hq).1
  rw [plusFAt_cls, plusFAt_rep, plusFAt_station] at h
  have hc : (plusRefSR X Cp₀ finite hcoupon).cls q = some (plusWrapCls X q) := (Option.some_get _).symm
  rw [hc] at h
  exact (mem_reachedAt _ _).mpr h

/-- The wraps of the list of the discs of the root with seams. -/
local notation "𝐖𝐫" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 4000000 in
/-- **The offset printed by `plusWrapOffP` is the offset of the wrapped disc** when the key is read along its node:
at an entry `t` of a closed record of the run that is a wrap by the string `Y`, whose key is at the node `Y_n`, when the
permutation of the node is that of the string. -/
theorem plusWrapOffP_inner {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐖𝐫}
    (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    (hnode : nodePerm (T := 𝐓𝐋) (plusDgAt X (plusFoldText X S x)) (𝐥𝐭 x) Yn = wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗)) :
    (plusWrapOffP X S).run (𝐈 x t ht) =
      pathOffset (plusRunStepLift' X S (plusSeamCands X) x) (((𝐋' x)[t]).2.1 ++ wrapSteps) := by
  rw [plusWrap_innerOffset X S h ht hk, plusWrapOffP_run]
  simp only [hkey, Option.getD_some]
  rw [hnode]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The offset printed by `plusWrapOffRP` is the offset of the wrapped disc** when the key is read along the dual of
its node: at an entry `t` that is a wrap by the string `Y`, whose key is at the node `Y_n`, when the permutation of the
node is the inverse of that of the string. -/
theorem plusWrapOffRP_inner {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐖𝐫}
    (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    (hnode : nodePerm (T := 𝐓𝐋) (plusDgAt X (plusFoldText X S x)) (𝐥𝐭 x) Yn = (wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗))⁻¹) :
    (plusWrapOffRP X S).run (𝐈 x t ht) =
      pathOffset (plusRunStepLift' X S (plusSeamCands X) x) (((𝐋' x)[t]).2.1 ++ wrapSteps) := by
  rw [plusWrap_innerOffset X S h ht hk, plusWrapOffRP_run]
  simp only [hkey, Option.getD_some]
  rw [hnode, inv_inv]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The class of the image of the station of a wrap along its node lies among the stations of the wrapped disc**
(the premise `hcl` of `plusWrap_givenPremises_at`): at an entry `t` of a closed record of the run that is a wrap of
`d` by the string `Y`, whose key is at the node `Y_n` with the permutation of the string, the representative of
the class of the image of the station under the inverse of the matching of `Y_n` at the offset printed by `plusWrapOffP`
is a station of `d` at the position of the wrap followed by `wrapSteps`. -/
theorem plusWrap_hcl (words : List GroupWordNode) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐖𝐫}
    (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    (hnode : nodePerm (T := 𝐓𝐋) (plusDgAt X (plusFoldText X S x)) (𝐥𝐭 x) Yn = wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗))
    (g : plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
    (z : Fin (plusFoldArity X S x) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) :
    plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X
      (((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).m Yn g z
        ((plusWrapOffP X S).run (𝐈 x t ht))).symm ((𝐋' x)[t]).2.2)) ∈
      plusRunStations' X S (plusSeamCands X) x d (((𝐋' x)[t]).2.1 ++ wrapSteps) := by
  have hm := plusWrap_rep_mem_reachedAt X S Cp₀ finite hcoupon words x
    (plusWrap_hω X S Cp₀ finite hcoupon words ht hkey g z)
  have he : plusRunStations' X S (plusSeamCands X) x d (((𝐋' x)[t]).2.1 ++ wrapSteps) =
      reachedAt (𝐓𝐋𝐔) (𝐌) ((plusWrapOffP X S).run (𝐈 x t ht)) := by
    rw [plusWrapOffP_inner X S h ht hk hkey hnode]
    rfl
  rw [he]
  exact hm

set_option maxHeartbeats 4000000 in
/-- **The image of the station of a wrap along the dual of its node is a station of the wrapped disc**: at an entry
`t` whose key is at the node `Y_n`, the image of the station `ω = (ρ, c)` under the matching of `Y_n` with the names
`g` at the offset `ρ` is a station of the offset printed by `plusWrapOffRP`. -/
theorem plusWrap_hω_dual (words : List GroupWordNode) {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Yn : ℕ}
    {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    (g : plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
    (z : Fin (plusFoldArity X S x) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) :
    (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station ((plusWrapOffRP X S).run (𝐈 x t ht))
      ((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).m Yn g z ((𝐋' x)[t]).2.2.1
        ((𝐋' x)[t]).2.2) := by
  have he : (plusWrapOffRP X S).run (𝐈 x t ht) =
      (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).offR Yn ((𝐋' x)[t]).2.2.1 := by
    rw [plusWrapOffRP_eq X S Cp₀ finite hcoupon words]
    simp only [hkey, Option.getD_some]
    rfl
  rw [he]
  refine plusFAt_station_fwd X S Cp₀ finite hcoupon words x _ _ Yn g z _ _ ?_
  rw [plusFAt_station]
  exact ⟨rfl, plusRunList'_reached X S ht⟩

set_option maxHeartbeats 4000000 in
/-- **The class of the image of the station of a wrap along the dual of its node lies among the stations of the
wrapped disc**: at an entry `t` that is a wrap of `d` by the string `Y`, whose key is at the node `Y_n` with the
inverse of the permutation of the string, the representative of the class of the image of the station `ω = (ρ, c)`
under the matching of `Y_n` at `ρ` is a station of `d` at the position of the wrap followed by `wrapSteps`. -/
theorem plusWrap_hcl_dual (words : List GroupWordNode) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐖𝐫}
    (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    (hnode : nodePerm (T := 𝐓𝐋) (plusDgAt X (plusFoldText X S x)) (𝐥𝐭 x) Yn = (wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗))⁻¹)
    (g : plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
      (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
    (z : Fin (plusFoldArity X S x) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) :
    plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X
        ((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).m Yn g z ((𝐋' x)[t]).2.2.1
          ((𝐋' x)[t]).2.2)) ∈
      plusRunStations' X S (plusSeamCands X) x d (((𝐋' x)[t]).2.1 ++ wrapSteps) := by
  have hm := plusWrap_rep_mem_reachedAt X S Cp₀ finite hcoupon words x
    (plusWrap_hω_dual X S Cp₀ finite hcoupon words ht hkey g z)
  have he : plusRunStations' X S (plusSeamCands X) x d (((𝐋' x)[t]).2.1 ++ wrapSteps) =
      reachedAt (𝐓𝐋𝐔) (𝐌) ((plusWrapOffRP X S).run (𝐈 x t ht)) := by
    rw [plusWrapOffRP_inner X S h ht hk hkey hnode]
    rfl
  rw [he]
  exact hm


/-! ## The side of the key and the offset at either side -/

/-- **The side of the key of an entry**: whether its occurrence reads the node along its dual (the reversal flag of
the block of the occurrence, `false` without a key). -/
def plusWrapSide (k : Option WrapKey) : Bool := (decB (k.getD (0, [], 0)).2.2).rev

/-- **The side of the key of the entry**, as a program. -/
def plusWrapSideP : Program 𝐈𝐧 Bool 𝐈𝐁 BB :=
  isNatProgram ((projectSecond _ _).comp (unpairProgram.comp ((projectSecond _ _).comp (unpairProgram.comp
    ((projectSecond _ _).comp (unpairProgram.comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((optionGetD wrapKeyBits (0, [], 0)).comp (plusWrapKeyP X)))))))))) 1

theorem plusWrapSideP_run (i : 𝐈𝐧) : (plusWrapSideP X).run i = plusWrapSide i.1.2.1.2.2.2.2 := by
  simp only [plusWrapSideP, isNatProgram_run, Program.comp_run, projectSecond_run, unpairProgram_run,
    optionGetD_run, plusWrapKeyP_run, plusWrapSide, decB]

/-- **The offset of the entry of a wrap at either side of its key**, as a program: the lift `ρ` of the station when
the key reads its node along the dual (`plusWrapRhoP`), the offset `π_Y ρ` on the dual side of the node otherwise
(`plusWrapOffP`). -/
def plusWrapOffBP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟) :=
  ifProgram (plusWrapSideP X) (plusWrapRhoP X) (plusWrapOffP X S)

theorem plusWrapOffBP_run (i : 𝐈𝐧) :
    (plusWrapOffBP X S).run i = if plusWrapSide i.1.2.1.2.2.2.2 then i.1.2.2.1 else (plusWrapOffP X S).run i := by
  simp only [plusWrapOffBP, ifProgram_run, plusWrapSideP_run, plusWrapRhoP_run]

set_option maxHeartbeats 4000000 in
/-- **The station premise of an entry of a wrap at either side of its key**, at the offset printed by
`plusWrapOffBP`: when the key reads its node along the dual, the station `ω` of the entry is a station of the offset
(the premise `hst` of the forward matching); otherwise, at every tuple and for every bijection `g`, the inverse of the
matching of the node of the key at the offset carries `ω` to a station of the offset (the premise `hω`). -/
theorem plusWrap_offB_station (words : List GroupWordNode) {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ((decB o.2).rev = true → (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station
        ((plusWrapOffBP X S).run (𝐈 x t ht)) ((𝐋' x)[t]).2.2) ∧
      ((decB o.2).rev = false → ∀ (g : plusGL X (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
        (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
        (z : Fin (plusFoldArity X S x) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
        (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station ((plusWrapOffBP X S).run (𝐈 x t ht))
          (((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).m Yn g z
            ((plusWrapOffBP X S).run (𝐈 x t ht))).symm ((𝐋' x)[t]).2.2)) := by
  have hs : plusWrapSide (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = (decB o.2).rev := by
    rw [hkey]
    rfl
  refine ⟨fun hb => ?_, fun hb g z => ?_⟩
  · rw [plusWrapOffBP_run]
    simp only [hs, hb, ↓reduceIte]
    rw [plusFAt_station]
    exact ⟨rfl, plusRunList'_reached X S ht⟩
  · rw [plusWrapOffBP_run]
    simp only [hs, hb, Bool.false_eq_true, ↓reduceIte]
    exact plusWrap_hω X S Cp₀ finite hcoupon words ht hkey g z

end SymPlGH.Paper.Section14Record
