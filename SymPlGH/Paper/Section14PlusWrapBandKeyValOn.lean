module

public import SymPlGH.Paper.Section14PlusWrapKeyValOn
public import SymPlGH.Paper.Section14PlusWrapBandDrop
public import SymPlGH.Paper.Section14PlusDiscBandExpand

/-!
# The value of the key of a wrap by a band, at a closed text (proof of Lemma 14.36, Rule 2)

At a key whose disc is a wrap `.wrap [] Xs (.ident Xs) da` by a band of old letters, the expression of the key is the
expansion `plusBandX Xs ed` of the wrap round the expansion `ed` of `da` (`plusBand_expand`); the readers of its cups
read the letters of the band and their duals (`readLetters_plusBandCup`), old letters, and so none lies at a colour turn.
With the colour summands summed, the value of the key at the labels a tuple names is the station row of
`plusBandX Xs ed'`, `ed'` the expansion `ed` with its readers at the colour turns replaced, at the labels `bandDropLab`
(`plusKeyDiscSumOn_band_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record



open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)


omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- The letters read by the cups of a band are read by the cup of one of its letters. -/
theorem readLetters_bandCupE_mem {n : ℕ} {S : CouponSignature n} {ι : Type} {fa fb : ι → Fin n}
    (rc : ∀ x, Expr S [] [fa x, fb x]) : ∀ (Xs : List ι) {a : Fin n},
    a ∈ Expr.readLetters (bandCupE rc Xs) → ∃ x ∈ Xs, a ∈ Expr.readLetters (rc x)
  | [], a, h => by simp [bandCupE, Expr.readLetters] at h
  | [x], a, h => ⟨x, List.mem_singleton_self _, h⟩
  | x :: x' :: Xs, a, h => by
      change a ∈ Expr.readLetters (rc x) ++ (Expr.readLetters (Expr.id (S := S) [fa x]) ++
        (Expr.readLetters (bandCupE rc (x' :: Xs)) ++ Expr.readLetters (Expr.id (S := S) [fb x]))) at h
      simp only [Expr.readLetters, List.nil_append, List.append_nil, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hy'⟩ := readLetters_bandCupE_mem rc (x' :: Xs) h
        exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

set_option maxHeartbeats 4000000 in
/-- The read cups of a band read the letters of the band and their duals. -/
theorem readLetters_plusBandCup (Xs : List Letter) {a : Fin (𝐔).letters}
    (h : a ∈ Expr.readLetters (Expr.tensor (Expr.id (S := (𝐔).signature) [])
      (bandCupE (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs))) :
    a ∈ (Xs ++ WordNode.dualWord Xs).map 𝐥𝐨 := by
  change a ∈ [] ++ _ at h
  rw [List.nil_append] at h
  obtain ⟨x, hx, hax⟩ := readLetters_bandCupE_mem _ Xs h
  have hr : Expr.readLetters (plusRC X (routeTyping X) (concExtra X) x) = ([x] ++ WordNode.dualWord [x]).map 𝐥𝐨 :=
    readLetters_readCup 𝐥𝐨 (readSlots_letterCupOf _ _) [x]
  rw [hr] at hax
  simp only [WordNode.dualWord, List.map_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.mem_append, List.mem_singleton] at hax
  simp only [List.map_append, List.mem_append, List.mem_map, WordNode.dualWord, List.mem_reverse]
  rcases hax with rfl | rfl
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨dualLetter x, ⟨x, hx, rfl⟩, rfl⟩

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a wrap by a band as a station row of the band, at a closed text** (Lemma 14.51 along a
band, in Rule 2 of the proof of Lemma 14.36): at a key whose disc is `.wrap [] Xs (.ident Xs) da` by a band of old
letters, listed with their duals, with the colour summands summed, the data of the key are the expansion
`plusBandX Xs ed` round the expansion `ed` of `da`, with labels `lab`, standing at the position of the key at the
coordinate `o`, no reader of the cups lying at a colour turn; and at the labels a tuple names, the value of the key is
the station row of `plusBandX Xs ed'`, `ed'` the expansion `ed` with its readers at the colour turns shifted by
`o + bandOff` replaced, at the labels `bandDropLab`. -/
theorem plusKeyDiscSumOn_band_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Xs : List Letter}
    (hne : Xs ≠ []) (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    ∃ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) ∧
        DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
        (∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) [])
            (bandCupE (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs)),
          (𝐜𝐪 r₀) (i + 1 + o) = false) ∧
        (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
            (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
          stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
            ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs (dropReads (fun i => (𝐜𝐪 r₀)
              (i + bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X))
                Xs + o)) ed)))
            ((𝐔).labelsToMirrors _ (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (fun i => (𝐜𝐪 r₀)
              (i + bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X))
                Xs + o)) (lab z)))
            (frontOfNums (bandLeftW 𝐥𝐨 Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) (frZ r₀ t k z))
            (frontOfNums_letters _ _) k.2.2.2 := by
  have hfk : ∀ {Y : Word}, (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y) →
      (∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) → ∀ {j : ℕ} {a : Fin (𝐔).letters},
      a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 → (Expr.kindIdx t.E).getD j 0 = a.succ → (𝐜𝐪 r₀) j = false := by
    intro Y hl hold j a ha hk
    subst hws
    by_contra hc
    obtain ⟨a', ha', hc'⟩ := plusColourCoords_kind (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
      (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (Bool.eq_true_of_not_eq_false hc)
    have e : a' = a := Fin.succ_injective _ (ha'.symm.trans hk)
    subst e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [plus_colF_old X (hl b hb) (old_of_mem_pair X hold r₀ hb)] at hc'
    cases hc'
  have hd := hex.choose_spec
  have he := hd.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  have he2 := (congrArg (fun w => CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) w
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))) hws).symm.trans he
  rw [hk] at he2
  obtain ⟨vd, ed, pd, hD, hE⟩ := plusBand_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program Xs hne
    hXs da he2
  have hpl : (concreteCat X).Listed (Xs ++ dualStr (𝐊 r₀) Xs) := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (hXs b hb).1
    · rw [dualStr_eq] at hb
      simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact (hXs c hc).2
  have hdisc := DiscAt.kindIdx_getD hd.2
  have hkE := congrArg (fun y : Σ u v, Expr (𝐔).signature u v => Expr.kindIdx y.2.2) hE
  have haE := congrArg (fun y : Σ u v, Expr (𝐔).signature u v => Expr.arity y.2.2) hE
  simp only at hkE haE
  have hfree : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) [])
      (bandCupE (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs)),
      (𝐜𝐪 r₀) (i + 1 + hex.choose.o) = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have haw : a ∈ (Xs ++ dualStr (𝐊 r₀) Xs).map 𝐥𝐨 := by
      rw [dualStr_eq]
      exact readLetters_plusBandCup X Xs (List.mem_of_getElem? ha)
    have hlt : i + 1 < Expr.arity hex.choose.e := by
      rw [haE]
      have := readSlots_lt _ i hi
      show i + 1 < 1 + Expr.arity (Expr.tensor (Expr.id (S := (𝐔).signature) [])
        (bandCupE (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs)) + _
      omega
    refine hfk hpl hold haw ?_
    rw [hdisc.2 _ hlt, hkE]
    change (Expr.kindIdx (Expr.comp _ _)).getD _ 0 = _
    rw [kindIdx_comp_left _ _ (readSlots_lt _ i hi)]
    exact hka
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl _ hex hz]
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE hfree
  cases hE
  have hdr := dropReads_bandX (plusRC X (routeTyping X) (concExtra X)) Xs ed (fun i => (𝐜𝐪 r₀) (i + dob)) hfree
  have hl := dropLab_bandX_heq (plusRC X (routeTyping X) (concExtra X)) Xs ed (fun i => (𝐜𝐪 r₀) (i + dob)) hfree
    (dlab z)
  refine ⟨vd, ed, pd, dlab, dW, dob, by rw [hws]; exact hD, hd.2, hfree, ?_⟩
  exact plus_stationRow_heq X hdr _ _ hl _ _ _ _

end SymPlGH.Paper.Section14Record
