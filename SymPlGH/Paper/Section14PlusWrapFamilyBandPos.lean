module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapMatchAt
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlot
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsTrans
public import SymPlGH.Paper.Section14PlusWrapFamilyBandLeaf
public import SymPlGH.Paper.Section14PlusWrapFamilyBandWord

/-!
# Lemma 14.36: the numbers of the selected word of the key of a wrap by a band

At an entry of a closed record of the run that is a wrap by a band `Xs` whose key is the occurrence `o` of the node
`Y_n`, with `Xs` the word of `Y_n`, the number at the position `j` of the selected word of `Y_n` with the names `a_o`
of the occurrence, standing at the lift `π_{Y_n} ρ`, is the front number of the right letter of the dual of the `j`-th
letter of the band (`plusWrapBand_pos_false`; the premise `hp` of `visMatch_symm_band_of_pos`). The entry at `j` is the
letter of the leaf reached from `Y_n` at `j` (`selOf_get_desc`) at the slot of its name moved by the bijection of the
occurrence reached (Lemma 14.47); that occurrence carries the letter `j` of `o` (`selDesc_block`); a turn carried there
at the coordinate of the right letter gives that name its number (`plusWrapSlot_name_prescribed`), which is the front
number at that coordinate.

* `word_getElem?`: the letter `j` of a typed word;
* `plusFrontVarsKinds_at`: the reader at a front variable is the letter of the front at its lift;
* `aOcc_congr`: the bijections of the occurrences depend on the lists through their transitions only;
* `plusAOcc_coe`: at a point of `Inv` the bijection of an occurrence read in the bijections of the strings is the list
  of the occurrence;
* `plusWrapBand_pos_false`: **the numbers of the selected word of the key are the front numbers of the right letters**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations.RibbonDiagram

variable {D : RibbonDiagram} {M : Type*} [Group M] {lv lv' : ℕ → M} (htr : ∀ Y k, D.trV lv Y k = D.trV lv' Y k)

include htr in
/-- **The bijections of the occurrences depend on the lists through their transitions only.** -/
theorem aOcc_congr (s : List (ℕ × ℕ)) : ∀ Y o, D.aOcc lv Y s o = D.aOcc lv' Y s o := by
  induction s with
  | nil =>
      intro Y o
      simp only [aOcc]
      unfold AV IV
      rw [D.rG_congr htr, show D.trV lv Y = D.trV lv' Y from funext (htr Y)]
  | cons pc s ih =>
      intro Y o
      obtain ⟨P, c⟩ := pc
      simp only [aOcc]
      rw [ih, D.CV_congr htr]

end SymPlGH.Paper.Decorations.RibbonDiagram

namespace SymPlGH.Evaluation.Odd.Record.LiftedLetters

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H)

/-- **The letter `j` of a typed word** is the untyped letter at the lift past the first `j` letters. -/
theorem word_getElem? : ∀ (W : List (Fin n)) (m : H) (j : ℕ) (hj : j < W.length),
    (T.word W m)[j]? = some (T.lo (wordPerm T.σ (W.take j) * m) W[j])
  | [], _, _, hj => absurd hj (by simp)
  | a :: W, m, 0, _ => by simp [LiftedLetters.word]
  | a :: W, m, j + 1, hj => by
      simp only [LiftedLetters.word, List.getElem?_cons_succ, List.take_succ_cons, wordPerm_cons,
        List.getElem_cons_succ]
      rw [word_getElem? W (T.σ a * m) j (by simpa using hj), mul_assoc]

end SymPlGH.Evaluation.Odd.Record.LiftedLetters

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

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


/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The slot width of the expansion. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slot of a fixed slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The operation of the datum. -/
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The Mal'tsev property of the operation. -/
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The operation preserves the family. -/
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The bijections of the strings. -/
local notation "𝐆" => plusG X 𝐡𝐦 𝐡𝐟
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
/-- The list of a bijection of the strings. -/
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
/-- The summands: pairs of a lift and a block. -/
local notation "𝛀" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The visible classes, and none. -/
local notation "𝐊𝐜" => Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes)
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The letters of the names. -/
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
/-- The chosen block. -/
local notation "𝐜₀" => Classical.arbitrary (Fin (plusML X (routeTyping X) (concExtra X)).blocks)
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The letters of the nodes are line letters. -/
local notation "𝐡𝐱" => plusLineLetterOf_isLine X S (plusOldLetter X) (plusOldLetter_isLine X)

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul

local notation "𝐅𝐭" => plusFAt X S Cp₀ finite hcoupon words input (some ⟨r, t⟩)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐊𝐩" => plusKinds (concreteCat X) (Record.program r)
local notation "𝐰𝐫" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The lists of the leaves read in the bijections of the strings. -/
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)
/-- The names of the leaves. -/
local notation "𝐧𝐮" => plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))
/-- The right front of a wrap by the band `Xs` read off the front numbers. -/
local notation "𝐭𝐅" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusFrontVarNums X r t (plusRouteHid X r t) fv z (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - m)))

/-- The right front of a wrap by the band `Xs` read off the numbers prescribed at the coordinates `Cf`. -/
local notation "𝐭𝐂" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))

set_option maxHeartbeats 6000000

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- **The reader at a front variable is the letter of the front at its lift**: at the position `k` of a front `ls`
ending at the right lift `ρ`, the label coordinate `fv[k]` is a reader of the typed letter of `ls[k]` at the left lift
past the letters from the `k`-th on. -/
theorem plusFrontVarsKinds_at (r : Record) (t : PlusClosedText X Cp r) (ρ : 𝐎𝐟) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ) (k : ℕ) (a : Fin (𝐔).letters), ls[k]? = some a →
      PlusFrontVarsKinds X r t ρ ls fv →
      (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD k 0) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ (ls.drop k) ρ) a)
  | [], _, _, _, hk, _ => by simp at hk
  | b :: w, fv, 0, a, hk, h => by
      simp only [PlusFrontVarsKinds] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have e : leftLift (𝐓𝐋𝐔).σ (b :: w) ρ = leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ) :=
        leftLift_append _ [b] w ρ
      rw [List.drop_zero, e]
      exact h.2.1
  | b :: w, fv, k + 1, a, hk, h => by
      simp only [PlusFrontVarsKinds] at h
      have ih := plusFrontVarsKinds_at r t ρ w fv.tail k a (by simpa using hk) h.2.2
      have e : fv.tail.getD k 0 = fv.getD (k + 1) 0 := by cases fv <;> simp
      rw [e] at ih
      simpa using ih

/-- Dropping past a first part and `i` more. -/
theorem drop_append_length {α : Type*} : ∀ (A B : List α) (i : ℕ), (A ++ B).drop (A.length + i) = B.drop i
  | [], B, i => by simp
  | a :: A, B, i => by
      rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.drop_succ_cons]
      exact drop_append_length A B i

/-- Dropping the last `j + 1` letters of a reversed list leaves the reversed first `j + 1` letters. -/
theorem drop_reverse_take {α : Type*} (U : List α) (j : ℕ) (hj : j < U.length) :
    U.reverse.drop (U.length - 1 - j) = (U.take (j + 1)).reverse := by
  have e : U.reverse = (U.drop (j + 1)).reverse ++ (U.take (j + 1)).reverse := by
    conv_lhs => rw [← List.take_append_drop (j + 1) U]
    rw [List.reverse_append]
  have hl : (U.drop (j + 1)).reverse.length = U.length - 1 - j := by simp; omega
  rw [e, ← hl, ← Nat.add_zero (U.drop (j + 1)).reverse.length, drop_append_length, List.drop_zero]

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- **At a point of `Inv` the bijection of an occurrence read in the bijections of the strings is the list of the
occurrence** (Lemma 14.47). -/
theorem plusAOcc_coe {input : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run input).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    (((𝐃𝐠).aOcc (fun ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)) Y s o : 𝐆𝐋) : Equiv.Perm 𝐆𝐒) =
      (𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) Y s o) := by
  rw [RibbonDiagram.aOcc_map (𝐇) (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)]
  have e1 : (((𝐃𝐠).aOcc (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ) Y s o : 𝐆) : 𝔊) =
      (𝐃𝐠).aOcc (fun ℓ => ((plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ : 𝐆) : 𝔊)) Y s o :=
    (RibbonDiagram.aOcc_map (𝐆).subtype (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ) s Y o).symm
  have e2 : (𝐃𝐠).aOcc (fun ℓ => ((plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ : 𝐆) : 𝔊)) Y s o =
      (𝐃𝐠).aOcc (plusLv X r t.hE z) Y s o :=
    RibbonDiagram.aOcc_congr (fun Y' k => plusLvG_trV X S 𝐡𝐦 𝐡𝐟 r t.hE words h hz Y' k) s Y o
  apply Equiv.ext
  intro v
  show (𝐋𝐇) (((𝐃𝐠).aOcc (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ) Y s o : 𝐆) : 𝔊) v = _
  rw [e1, e2]

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- The number of an entry of a front read off numbers. -/
theorem frontOfNums_pos_of {n : ℕ} {readers : Fin n → ℕ} (w : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a))
    (k : ℕ) (a : Fin n) (ha : w[k]? = some a) : (frontOfNums w f).pos k = (f k a).val := by
  induction w generalizing f k with
  | nil => simp at ha
  | cons b w ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst a
      rfl
    | succ k =>
      exact ih (fun j => f (j + 1)) k (by simpa only [List.getElem?_cons_succ] using ha)

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band are the numbers of its right letters at given
coordinates** (the premise `hp` of `visMatch_symm_band_of_pos`, Rule 2 of the proof of Lemma 14.36): at a closed record
of the run, a point `z` of `Inv`, a node `Y_n` with an occurrence `o` on its path whose word is the band `Xs` of old
letters, the names `a_o` of `o`, and coordinates `Cf` of the right letters from the outside in whose readers are the
right letters at their lifts from `ρ`, each carrying a turn by the letter of `o` of the same number, the number at the
position `j` of the selected word of `Y_n` standing at `π_{Y_n} ρ` is the number prescribed at the coordinate of that
right letter. -/
theorem plusWrapBand_pos_false_at {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, false))
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf j) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse ρ) ((𝐥) (dualLetter Xs[j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf j = (𝐰𝐜)[m] ∧
      (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    ∀ j < (𝐭𝐂).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z
        (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)) j = (𝐭𝐂).pos j := by
  intro j hj
  have htl : (𝐭𝐂).letters = Xs.map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
  have htlen : (𝐭𝐂).length = Xs.length := by
    have e := congrArg List.length htl
    simpa [TSel.letters] using e
  have hjX : j < Xs.length := htlen ▸ hj
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hfl : Record.flen 𝐂 𝐊 r Yn = Xs.length := by
    rw [hword]; simp [portWordAt]
  obtain ⟨hc, -, -, -, hi, hp, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have hD := closed_pathsWF (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hp.covered hc hp.runs hflat
  have hcatw := plusTws_cat_refs X S h
  have hcat : ∀ Y a b, (𝐃𝐠).progNode Y = .cat a b → a < Y ∧ b ≤ Y := by
    intro Y a b he
    by_cases hY : Y < (𝐂).n0 r.program
    · rw [progNode_rd hY] at he
      cases hq : (𝐰𝐫).getD Y .empty with
      | cat a' b' =>
          rw [hq] at he
          simp only [convNode, PNode.cat.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hcatw Y hY a' b' hq
      | empty => rw [hq] at he; simp [convNode] at he
      | letter _ _ => rw [hq] at he; simp [convNode] at he
      | dual _ => rw [hq] at he; simp [convNode] at he
    · rw [progNode_rd_ge (not_lt.mp hY)] at he
      cases he
  have hYnD : Yn < (𝐃𝐠).nNodes := by rw [nNodes_rd]; exact hYn
  have hjl : j < (𝐃𝐠).len Yn := by rw [len_rd Yn hYn, hfl]; exact hjX
  have hgA : g = (𝐃𝐠).aOcc (𝐥𝐯 z) Yn o.1 o.2 :=
    Subtype.ext (hg.trans (plusAOcc_coe X S Cp₀ finite hcoupon h t words hz Yn o.1 o.2).symm)
  subst hgA
  obtain ⟨hleaf, hxo, hE⟩ := selOf_get_desc 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
    (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) hcat hD
    (fun e (x : 𝐆𝐒) => if x.1 = (𝐓𝐃).letterSort e then x.2.val else 0)
    (fun Y x l => by unfold plusSlotOfName; split_ifs <;> rfl)
    (fun e x => by simp only [plusTDatum_sort_dual]) Yn o hYnD ho j hjl
  obtain ⟨e, he, hev⟩ := hE z (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)
  obtain ⟨hY'n, hbl, hlet⟩ := selDesc_block hcatw Yn hYn o j (by rw [hfl]; exact hjX)
  obtain ⟨m, hm, hfvm, hcarY⟩ := hcar j hjX
  have hcar' : (blockLetter (𝐰) ((𝐃𝐠).selDesc Yn j o.1).1
      (Record.occOf 𝐂 𝐊 r (((𝐃𝐠).selDesc Yn j o.1).2, o.2)) 0, m) ∈ (𝐓𝐬) := by
    rw [show (𝐰) = (𝐰𝐫) from rfl, hbl]
    exact hcarY
  generalize hq : (𝐃𝐠).selDesc Yn j o.1 = q at hleaf hxo hev hY'n hbl hlet hcar'
  -- the leaf and its letter
  have hpl := hleaf
  rw [progNode_rd hY'n] at hpl
  obtain ⟨c0, o0, hlet0⟩ : ∃ c0 o0, (𝐰𝐫).getD q.1 .empty = .letter c0 o0 := by
    cases hq' : (𝐰𝐫).getD q.1 .empty with
    | letter c0 o0 => exact ⟨c0, o0, rfl⟩
    | empty => rw [hq'] at hpl; simp [convNode] at hpl
    | cat _ _ => rw [hq'] at hpl; simp [convNode] at hpl
    | dual _ => rw [hq'] at hpl; simp [convNode] at hpl
  have hw0 : (𝐰𝐫).word q.1 = [(c0, o0)] := by rw [word_eq_readBefore, hlet0]; rfl
  have hold' : c0 ∈ (𝐂).oldNames := by
    rw [hw0] at hlet
    cases hq' : ((𝐰𝐫).word Yn)[j]? with
    | none => rw [hq'] at hlet; simp at hlet
    | some l =>
        rw [hq'] at hlet
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hlet
        rw [hlet]
        exact hold l (List.mem_of_getElem? hq')
  have hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) q.1 :=
    ⟨c0, o0, hlet0, plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X) hold' o0⟩
  have hk0 := hkind j hjX
  rw [hfvm] at hk0
  -- the name of the leaf
  obtain ⟨a', hLE, hs1, hs2⟩ := plusWrapSlot_name_prescribed X S h t words (fun s => ⟨0, hpos s⟩) (plusZeroSl X)
    hm hleaf hlab hxo hcar' hz _ _ hk0
  have hcs := plusWrap_carrier_sort t.hE hm hcar' hLE hk0
  -- the letter of the entry
  have hW := plusNodeWord_word_run X S h hYn hold
  have htl' := plusWrap_bandWord_false X S h hYn hword hold
    (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))
  rw [htl] at htl'
  have hjW : j < (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).length := by
    have hjw : j < ((𝐰𝐫).word Yn).length := by
      have e := hfl
      simp only [Record.flen] at e
      omega
    rw [hW]
    exact lt_of_lt_of_eq hjw (List.length_map _).symm
  have hsel := selOf_letters (D := 𝐃𝐠) (letterOf := 𝐥𝐭 input) (dualL := dualAt)
    (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
    (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn ((𝐃𝐠).aOcc (𝐥𝐯 z) Yn o.1 o.2) z
    (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)
  have hlift : leftLift (𝐓𝐋).σ (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)
      (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ) = ρ := by
    rw [nodePerm_eq_wordPerm (𝐃𝐠) (𝐥𝐭 input) dualAt (plus_sigma_dual X (routeTyping X) (concExtra X)) Yn,
      leftLift, inv_mul_cancel_left]
  rw [hlift] at hsel
  have he1 : e.1 = (𝐓𝐋).lo (wordPerm (𝐓𝐋).σ ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).take j) * ρ)
      (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)[j] := by
    have e' := congrArg (fun l => l[j]?) hsel
    simp only [List.getElem?_map, he, Option.map_some] at e'
    rw [LiftedLetters.word_getElem? _ _ _ _ hjW] at e'
    exact Option.some.inj e'
  have hdj : (𝐥) (dualLetter Xs[j]) = dualAt (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)[j] := by
    have e' : (Xs.map fun x => (𝐥) (dualLetter x))[j]? =
        (List.map dualAt (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn))[j]? := congrArg (·[j]?) htl'
    erw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hjX, List.getElem?_eq_getElem hjW] at e'
    exact Option.some.inj e'
  have hL : leftLift (𝐓𝐋𝐔).σ ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse ρ =
      (𝐓𝐋).σ (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)[j] *
        (wordPerm (𝐓𝐋).σ ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).take j) * ρ) := by
    have e3 : ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse =
        ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).take (j + 1)).reverse.map dualAt := by
      erw [htl', ← List.map_take, List.map_reverse]
      rfl
    rw [e3]
    unfold leftLift
    erw [wordPerm_reverse_dual dualAt (plus_sigma_dual X (routeTyping X) (concExtra X))]
    rw [inv_inv, List.take_add_one, List.getElem?_eq_getElem hjW, Option.toList_some, wordPerm_append]
    simp [mul_assoc]
  have hsortE : (𝐓𝐃).letterSort e.1 = (𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
      ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse ρ) ((𝐥) (dualLetter Xs[j]))) := by
    rw [hL, hdj, he1]
    exact (plusTDatum_sort_dual X (routeTyping X) (concExtra X) _).symm.trans
      (congrArg (𝐓𝐃).letterSort (plus_lo_dual X (routeTyping X) (concExtra X) _ _).symm)
  -- the number
  have hposj : (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
      (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn ((𝐃𝐠).aOcc (𝐥𝐯 z) Yn o.1 o.2) z
      (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)) j = e.2.val := by
    simp [RecordDatum.posOf, he]
  have hact : ((𝐃𝐠).aOcc (𝐥𝐯 z) q.1 q.2 o.2 • 𝐧𝐮 q.1 z : 𝐆𝐒) =
      (𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z) := by
    show (((𝐃𝐠).aOcc (𝐥𝐯 z) q.1 q.2 o.2 : 𝐆𝐋) : Equiv.Perm 𝐆𝐒) (𝐧𝐮 q.1 z) = _
    rw [plusAOcc_coe X S Cp₀ finite hcoupon h t words hz]
  have hs1' : ((𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z)).1 = (𝐃).letterSort a' := hs1
  have hs2' : ((𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z)).2.val =
      (plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (𝐰𝐜)[m] ((𝐥) (dualLetter Xs[j]))).val := hs2
  have hsame : ((𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z)).1 = (𝐓𝐃).letterSort e.1 :=
    hs1'.trans (hcs.trans hsortE.symm)
  rw [hposj, hev, hact, ite_eq_left_iff.mpr (fun hn => absurd hsame hn), hs2']
  rw [frontOfNums_pos_of _ _ j ((𝐥) (dualLetter Xs[j])) (by simp [List.getElem?_eq_getElem hjX])]
  show _ = (plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf j) ((𝐥) (dualLetter Xs[j]))).val
  rw [hfvm]

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band are the numbers of its right letters at given
coordinates** (the premise `hp` of `visMatch_fwd_band_of_pos`, Rule 2 of the proof of Lemma 14.36): at a closed record
of the run, a point `z` of `Inv`, a node `Y_n` with an occurrence `o` on its path whose word read reversed with the
duals is the band `Xs` of old letters, the names `a_o` of `o`, and coordinates `Cf` of the right letters from the
outside in whose readers are the right letters at their lifts from `ρ`, the right letter `j` from the inside carrying a
turn by the letter `j` of `o`, the number at the position `j` of the selected word of `Y_n` standing at `ρ` is the
number prescribed at the coordinate of the right letter `|Xs| - 1 - j` from the outside. -/
theorem plusWrapBand_pos_true_at {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, true))
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf (Xs.length - 1 - j)) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) ρ) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf (Xs.length - 1 - j) = (𝐰𝐜)[m] ∧
      (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    ∀ j < (𝐭𝐂).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z
        ρ) j = (𝐭𝐂).pos ((𝐭𝐂).length - 1 - j) := by
  intro j hj
  have htl : (𝐭𝐂).letters = Xs.map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
  have htlen : (𝐭𝐂).length = Xs.length := by
    have e := congrArg List.length htl
    simpa [TSel.letters] using e
  have hjX : j < Xs.length := htlen ▸ hj
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hfl : Record.flen 𝐂 𝐊 r Yn = Xs.length := by
    rw [hword]; simp [portWordAt, WordNode.dualWord]
  obtain ⟨hc, -, -, -, hi, hp, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have hD := closed_pathsWF (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hp.covered hc hp.runs hflat
  have hcatw := plusTws_cat_refs X S h
  have hcat : ∀ Y a b, (𝐃𝐠).progNode Y = .cat a b → a < Y ∧ b ≤ Y := by
    intro Y a b he
    by_cases hY : Y < (𝐂).n0 r.program
    · rw [progNode_rd hY] at he
      cases hq : (𝐰𝐫).getD Y .empty with
      | cat a' b' =>
          rw [hq] at he
          simp only [convNode, PNode.cat.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hcatw Y hY a' b' hq
      | empty => rw [hq] at he; simp [convNode] at he
      | letter _ _ => rw [hq] at he; simp [convNode] at he
      | dual _ => rw [hq] at he; simp [convNode] at he
    · rw [progNode_rd_ge (not_lt.mp hY)] at he
      cases he
  have hYnD : Yn < (𝐃𝐠).nNodes := by rw [nNodes_rd]; exact hYn
  have hjl : j < (𝐃𝐠).len Yn := by rw [len_rd Yn hYn, hfl]; exact hjX
  have hgA : g = (𝐃𝐠).aOcc (𝐥𝐯 z) Yn o.1 o.2 :=
    Subtype.ext (hg.trans (plusAOcc_coe X S Cp₀ finite hcoupon h t words hz Yn o.1 o.2).symm)
  subst hgA
  obtain ⟨hleaf, hxo, hE⟩ := selOf_get_desc 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
    (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) hcat hD
    (fun e (x : 𝐆𝐒) => if x.1 = (𝐓𝐃).letterSort e then x.2.val else 0)
    (fun Y x l => by unfold plusSlotOfName; split_ifs <;> rfl)
    (fun e x => by simp only [plusTDatum_sort_dual]) Yn o hYnD ho j hjl
  obtain ⟨e, he, hev⟩ := hE z ρ
  obtain ⟨hY'n, hbl, hlet⟩ := selDesc_block hcatw Yn hYn o j (by rw [hfl]; exact hjX)
  obtain ⟨m, hm, hfvm, hcarY⟩ := hcar j hjX
  have hcar' : (blockLetter (𝐰) ((𝐃𝐠).selDesc Yn j o.1).1
      (Record.occOf 𝐂 𝐊 r (((𝐃𝐠).selDesc Yn j o.1).2, o.2)) 0, m) ∈ (𝐓𝐬) := by
    rw [show (𝐰) = (𝐰𝐫) from rfl, hbl]
    exact hcarY
  generalize hq : (𝐃𝐠).selDesc Yn j o.1 = q at hleaf hxo hev hY'n hbl hlet hcar'
  -- the leaf and its letter
  have hpl := hleaf
  rw [progNode_rd hY'n] at hpl
  obtain ⟨c0, o0, hlet0⟩ : ∃ c0 o0, (𝐰𝐫).getD q.1 .empty = .letter c0 o0 := by
    cases hq' : (𝐰𝐫).getD q.1 .empty with
    | letter c0 o0 => exact ⟨c0, o0, rfl⟩
    | empty => rw [hq'] at hpl; simp [convNode] at hpl
    | cat _ _ => rw [hq'] at hpl; simp [convNode] at hpl
    | dual _ => rw [hq'] at hpl; simp [convNode] at hpl
  have hw0 : (𝐰𝐫).word q.1 = [(c0, o0)] := by rw [word_eq_readBefore, hlet0]; rfl
  have hold' : c0 ∈ (𝐂).oldNames := by
    rw [hw0] at hlet
    cases hq' : ((𝐰𝐫).word Yn)[j]? with
    | none => rw [hq'] at hlet; simp at hlet
    | some l =>
        rw [hq'] at hlet
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hlet
        rw [hlet]
        exact hold l (List.mem_of_getElem? hq')
  have hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) q.1 :=
    ⟨c0, o0, hlet0, plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X) hold' o0⟩
  have hk0 := hkind j hjX
  rw [hfvm] at hk0
  -- the name of the leaf
  obtain ⟨a', hLE, hs1, hs2⟩ := plusWrapSlot_name_prescribed X S h t words (fun s => ⟨0, hpos s⟩) (plusZeroSl X)
    hm hleaf hlab hxo hcar' hz _ _ hk0
  have hcs := plusWrap_carrier_sort t.hE hm hcar' hLE hk0
  -- the letter of the entry
  have hW := plusNodeWord_word_run X S h hYn hold
  have htr := plusWrap_bandWord_true X S h hYn hword hold
    (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))
  have hU : (Xs.map fun x => (𝐥) (dualLetter x)).reverse = plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn := by
    rw [← htr, TSel.letters, List.map_reverse]
    change _ = (𝐭𝐂).letters.reverse
    rw [htl]
  have hjW : j < (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).length := by
    have hjw : j < ((𝐰𝐫).word Yn).length := by
      have e := hfl
      simp only [Record.flen] at e
      omega
    rw [hW]
    exact lt_of_lt_of_eq hjw (List.length_map _).symm
  have hsel := selOf_letters (D := 𝐃𝐠) (letterOf := 𝐥𝐭 input) (dualL := dualAt)
    (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
    (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn ((𝐃𝐠).aOcc (𝐥𝐯 z) Yn o.1 o.2) z ρ
  have he1 : e.1 = (𝐓𝐋).lo (wordPerm (𝐓𝐋).σ ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).take j) *
      leftLift (𝐓𝐋).σ (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn) ρ) (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)[j] := by
    have e' := congrArg (fun l => l[j]?) hsel
    simp only [List.getElem?_map, he, Option.map_some] at e'
    rw [LiftedLetters.word_getElem? _ _ _ _ hjW] at e'
    exact Option.some.inj e'
  have hxj : (𝐥) (dualLetter Xs[Xs.length - 1 - j]) = (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)[j] := by
    have e' : (Xs.map fun x => (𝐥) (dualLetter x)).reverse[j]? =
        (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)[j]? := congrArg (·[j]?) hU
    erw [List.getElem?_reverse (show j < (Xs.map fun x => (𝐥) (dualLetter x)).length by rw [hUl]; exact hjX),
      hUl, List.getElem?_map, List.getElem?_eq_getElem (show Xs.length - 1 - j < Xs.length by omega),
      List.getElem?_eq_getElem hjW] at e'
    exact Option.some.inj e'
  have hwp : wordPerm (𝐓𝐋).σ (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn) =
      wordPerm (𝐓𝐋).σ ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).drop j) *
        wordPerm (𝐓𝐋).σ ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).take j) := by
    conv_lhs => rw [← List.take_append_drop j (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn)]
    rw [wordPerm_append]
  have hLt : leftLift (𝐓𝐋𝐔).σ ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) ρ =
      wordPerm (𝐓𝐋).σ ((plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn).take j) *
        leftLift (𝐓𝐋).σ (plusNodeWord (𝐃𝐠) (𝐥𝐭 input) dualAt Yn) ρ := by
    rw [hU]
    unfold leftLift
    rw [hwp, mul_inv_rev, ← mul_assoc, mul_inv_cancel_left]
    rfl
  have hsortE : (𝐓𝐃).letterSort e.1 = (𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
      ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) ρ) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))) := by
    rw [he1, hxj, hLt]
  -- the number
  have hposj : (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
      (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn ((𝐃𝐠).aOcc (𝐥𝐯 z) Yn o.1 o.2) z
      ρ) j = e.2.val := by
    simp [RecordDatum.posOf, he]
  have hact : ((𝐃𝐠).aOcc (𝐥𝐯 z) q.1 q.2 o.2 • 𝐧𝐮 q.1 z : 𝐆𝐒) =
      (𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z) := by
    show (((𝐃𝐠).aOcc (𝐥𝐯 z) q.1 q.2 o.2 : 𝐆𝐋) : Equiv.Perm 𝐆𝐒) (𝐧𝐮 q.1 z) = _
    rw [plusAOcc_coe X S Cp₀ finite hcoupon h t words hz]
  have hs1' : ((𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z)).1 = (𝐃).letterSort a' := hs1
  have hs2' : ((𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z)).2.val =
      (plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (𝐰𝐜)[m] ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))).val := hs2
  have hsame : ((𝐋𝐇) ((𝐃𝐠).aOcc (plusLv X r t.hE z) q.1 q.2 o.2) (𝐧𝐮 q.1 z)).1 = (𝐓𝐃).letterSort e.1 :=
    hs1'.trans (hcs.trans hsortE.symm)
  rw [hposj, hev, hact, ite_eq_left_iff.mpr (fun hn => absurd hsame hn), hs2', htlen]
  rw [frontOfNums_pos_of _ _ (Xs.length - 1 - j) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))
    (by simp [List.getElem?_eq_getElem (show Xs.length - 1 - j < Xs.length by omega)])]
  show _ = (plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf (Xs.length - 1 - j))
      ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))).val
  rw [hfvm]

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- The reader at the front variable of the right letter of the dual of the letter `j` of a band. -/
theorem plusWrapBand_kind_false (r : Record) (t : PlusClosedText X Cp r) (ρ : 𝐎𝐟) {Xs : List Letter} {u : Word}
    {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗) fv)
    (j : ℕ) (hjX : j < Xs.length) :
    (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - j)) 0) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse ρ)
        ((𝐥) (dualLetter Xs[j]))) := by
  have hls : ((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗 =
      (Xs.map 𝐥𝐗 ++ (d.front (𝐊𝐩)).map 𝐥𝐗) ++ (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [Disc.front, dualStr, List.map_append, List.map_reverse, List.map_map, List.append_assoc]
    rfl
  have hAl : (Xs.map 𝐥𝐗 ++ (d.front (𝐊𝐩)).map 𝐥𝐗).length = Xs.length + (d.front (𝐊𝐩)).length := by simp
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hget : (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗)[Xs.length + (d.front (𝐊𝐩)).length +
      (Xs.length - 1 - j)]? = some ((𝐥) (dualLetter Xs[j])) := by
    rw [hls, ← hAl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_reverse (by rw [hUl]; omega), hUl, show Xs.length - 1 - (Xs.length - 1 - j) = j by omega]
    simp [List.getElem?_eq_getElem hjX]
  have hdrop : (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗).drop
      (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - j)) =
      ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse := by
    rw [hls, ← hAl, drop_append_length, ← hUl, drop_reverse_take _ j (by rw [hUl]; exact hjX)]
  have hk0 := plusFrontVarsKinds_at X r t ρ _ fv _ _ hget hfront
  rw [hdrop] at hk0
  exact hk0

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- The reader at the front variable of the right letter `j` from the inside of a band. -/
theorem plusWrapBand_kind_true (r : Record) (t : PlusClosedText X Cp r) (ρ : 𝐎𝐟) {Xs : List Letter} {u : Word}
    {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗) fv)
    (j : ℕ) (hjX : j < Xs.length) :
    (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD (Xs.length + (d.front (𝐊𝐩)).length + j) 0) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) ρ)
        ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))) := by
  have hls : ((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗 =
      (Xs.map 𝐥𝐗 ++ (d.front (𝐊𝐩)).map 𝐥𝐗) ++ (Xs.map fun x => (𝐥) (dualLetter x)).reverse := by
    simp only [Disc.front, dualStr, List.map_append, List.map_reverse, List.map_map, List.append_assoc]
    rfl
  have hAl : (Xs.map 𝐥𝐗 ++ (d.front (𝐊𝐩)).map 𝐥𝐗).length = Xs.length + (d.front (𝐊𝐩)).length := by simp
  have hUl : (Xs.map fun x => (𝐥) (dualLetter x)).length = Xs.length := by simp
  have hget : (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗)[Xs.length + (d.front (𝐊𝐩)).length + j]? =
      some ((𝐥) (dualLetter Xs[Xs.length - 1 - j])) := by
    rw [hls, ← hAl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_reverse (by rw [hUl]; omega), hUl]
    simp [List.getElem?_eq_getElem (show Xs.length - 1 - j < Xs.length by omega)]
  have hdrop : (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗).drop (Xs.length + (d.front (𝐊𝐩)).length + j) =
      (Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j := by
    rw [hls, ← hAl, drop_append_length]
  have hk0 := plusFrontVarsKinds_at X r t ρ _ fv _ _ hget hfront
  rw [hdrop] at hk0
  exact hk0

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band are the front numbers of its right letters**
(the premise `hp` of `visMatch_symm_band_of_pos`, Rule 2 of the proof of Lemma 14.36): at a closed record of the run,
a point `z` of `Inv`, a node `Y_n` with an occurrence `o` on its path whose word is the band `Xs` of old letters, the
names `a_o` of `o`, the readers at the front variables `fv` of the wrap being the letters of its front at their lifts
from `ρ`, and, for every letter `j` of the band, a turn carried by the letter `j` of `o` at the coordinate of the right
letter of its dual, the number at the position `j` of the selected word of `Y_n` standing at `π_{Y_n} ρ` is the front
number of that right letter. -/
theorem plusWrapBand_pos_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, false))
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) {u : Word} {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗) fv)
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      fv.getD (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - j)) 0 = (𝐰𝐜)[m] ∧
      (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    ∀ j < (𝐭𝐅).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z
        (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)) j = (𝐭𝐅).pos j := by
  intro j hj
  have htl : (𝐭𝐅).letters = Xs.map fun x => (𝐥) (dualLetter x) := frontOfNums_letters _ _
  refine plusWrapBand_pos_false_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ
    (fun m => fv.getD (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - m)) 0) (fun j hj => ?_) hcar j hj
  exact plusWrapBand_kind_false X r t ρ d fv hfront j hj

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
set_option maxHeartbeats 16000000 in
/-- **The numbers of the selected word of the key of a wrap by a band are the front numbers of its right letters** (the
premise `hp` of `visMatch_fwd_band_of_pos`, Rule 2 of the proof of Lemma 14.36): at a closed record of the run, a point
`z` of `Inv`, a node `Y_n` with an occurrence `o` on its path whose word read reversed with the duals is the band `Xs`
of old letters, the names `a_o` of `o`, the readers at the front variables `fv` of the wrap being the letters of its
front at their lifts from `ρ`, and, for every letter `j` of the band, a turn carried by the letter `j` of `o` at the
coordinate of the right letter `j` from the inside, the number at the position `j` of the selected word of `Y_n`
standing at `ρ` is the front number of that right letter, the right letter `|Xs| - 1 - j` from the outside. -/
theorem plusWrapBand_pos_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, true))
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ : 𝐎𝐟) {u : Word} {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗) fv)
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      fv.getD (Xs.length + (d.front (𝐊𝐩)).length + j) 0 = (𝐰𝐜)[m] ∧
      (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    ∀ j < (𝐭𝐅).length,
      (𝐓𝐃).posOf (stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z
        ρ) j = (𝐭𝐅).pos ((𝐭𝐅).length - 1 - j) := by
  intro j hj
  refine plusWrapBand_pos_true_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ
    (fun m => fv.getD (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - m)) 0) (fun j hj => ?_)
    (fun j hj => by simpa only [show Xs.length - 1 - (Xs.length - 1 - j) = j by omega] using hcar j hj) j hj
  have e := plusWrapBand_kind_true X r t ρ d fv hfront j hj
  simpa only [show Xs.length - 1 - (Xs.length - 1 - j) = j by omega] using e

end SymPlGH.Paper.Section14Record
