module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapReach
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos
public import SymPlGH.Paper.Section14PlusTextDiscLiftsE2
public import SymPlGH.Paper.Section14PlusC3LegsAgree
public import SymPlGH.Paper.Section14DiscLinkedBalance
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapDiscDiag

/-!
# The two legs of a letter of a read cap carry one name (Lemma 14.52, proof of Lemma 14.36)

A read cap of a word `w` of length `m` has `2m` turn coordinates, the readers of `w^∨ w`; the turns `k` and `2m-1-k`
are the two legs of one letter, carried by the one letter `(o, m-1-k)` of the cap (`plusCap_turn_pair`). When that
letter is reached by a chain from the reader of a variable of the text, one start per run gives the two turns one name
(`plusCap_names_mirror`, from `plusHiddenName_move`): the paired parts of a pairing lie on the same runs (Lemma 14.52). So at
the pairing of a closing whose cap stands at a position of the text, the two legs of every letter of the cap carry the
same number (`plusClose_legsAgree_of_chains`, `plusClose_legsAgree_of_linked`); the coordinate of the cap is that of
the pairing shifted past its disc and the identities before the cap (`plusClose_offAt_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

/-- The reader slots of a layer of readers are every third coordinate from `2`. -/
theorem readsSlots_getElem? {n : ℕ} : ∀ (ls : List (Fin n)) (i : ℕ), i < ls.length →
    (readsSlots ls)[i]? = some (3 * i + 2)
  | [], _, h => absurd h (by simp)
  | _ :: ls, 0, _ => rfl
  | _ :: ls, i + 1, h => by
      simp only [readsSlots, List.getElem?_cons_succ, List.getElem?_map]
      rw [readsSlots_getElem? ls i (by simp at h; omega), Option.map_some]
      congr 1

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐬" => turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0
local notation "𝐯𝐬" => varLetters c 0 0
local notation "𝐜𝐡" => LetterChainOK ws (plusPasses ws) c
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐕" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c
  (List.ofFn (plusCodes ws hE z))
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

/-! ## The turns of a read cap -/

section Turns

variable {ws : WordProgram}

/-- **The turn coordinates of a cap of `D⁺`** are the slots of the reader layer of its read cap. -/
theorem plusCap_wordCoords (qp : ℕ × Bool) :
    wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws) (.cap qp) =
      (readsSlots ((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨)).map (· + 1) := by
  have hcap : (𝐗).cap (portWordAt ws qp) = some (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt ws qp)) :=
    congrArg some (wordCapAt_noRail (portWordAt ws qp))
  change turnCoords (𝐗) (𝐜𝐮) ws (.cap qp) = _
  simp only [turnCoords, hcap]
  exact readSlots_readCap_of (readSlots_letterCapOf 𝐥𝐨 (𝐡𝐝)) _

/-- **The `i`-th turn coordinate of a cap of `D⁺`** is `3i + 3`. -/
theorem plusCap_wordCoords_getElem? (qp : ℕ × Bool) {i : ℕ} (hi : i < 2 * (portWordAt ws qp).length) :
    (wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws) (.cap qp))[i]? = some (3 * i + 3) := by
  rw [plusCap_wordCoords X qp, List.getElem?_map, readsSlots_getElem? _ i (by simp [WordNode.dualWord]; omega)]
  rfl

/-- **The two legs of a letter of a cap are carried by one letter**: the turns `k` and `2m-1-k` of a cap of a word of
length `m` whose first leaf is `o` are carried by the letter `(o, m-1-k)`. -/
theorem plusCap_turnLetters_pair (qp : ℕ × Bool) {k : ℕ} (hk : k < (portWordAt ws qp).length) (tb o : ℕ) :
    ((o + 0, (portWordAt ws qp).length - 1 - k), tb + k) ∈ turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns (.cap qp) tb o ∧
      ((o + 0, (portWordAt ws qp).length - 1 - k), tb + (2 * (portWordAt ws qp).length - 1 - k)) ∈
        turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns (.cap qp) tb o := by
  generalize hm : (portWordAt ws qp).length = m at hk ⊢
  have hsrc : runSrc ws (.cap (S := (𝐔).signature) qp) o =
      (lettersAt o m true).reverse ++ lettersAt o m false := by
    simp only [runSrc, hm]
  have hlen : (runSrc ws (.cap (S := (𝐔).signature) qp) o).length = 2 * m := by
    rw [hsrc]; simp [lettersAt]; omega
  simp only [turnLetters, List.mem_map, List.mem_range]
  refine ⟨⟨k, by rw [hlen]; omega, ?_⟩, ⟨2 * m - 1 - k, by rw [hlen]; omega, ?_⟩⟩
  · rw [hsrc, List.getD_eq_getElem _ _ (by simp [lettersAt]; omega), List.getElem_append_left (by simp [lettersAt]; omega)]
    simp [lettersAt, List.getElem_reverse]
  · rw [hsrc, List.getD_eq_getElem _ _ (by simp [lettersAt]; omega),
      List.getElem_append_right (by simp [lettersAt]; omega)]
    simp only [lettersAt, List.getElem_map, List.getElem_range, List.length_reverse, List.length_map,
      List.length_range, Nat.add_zero, Prod.mk.injEq, and_true]
    exact ⟨trivial, by omega⟩

end Turns

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

include hE in
set_option maxHeartbeats 3000000 in
/-- **The turns of the two legs of a letter of a cap at a position of the text** (Lemma 14.52): at a cap standing at the
position `p` of the text, the turns `mb + k` and `mb + (2m-1-k)` (`mb` the first turn index of the cap) are at the
coordinates `offAt E p + 3k + 3` and `offAt E p + 3(2m-1-k) + 3`, and both are carried by the letter
`(compressedBase c p 0, m-1-k)`. -/
theorem plusCap_turn_pair {p : List Step} {qp : ℕ × Bool} (hp : compressedSub c p = some (.cap qp)) {k : ℕ}
    (hk : k < (portWordAt ws qp).length) :
    (𝐰𝐜)[compressedTurnBase (nTurns (𝐗) ws (𝐜𝐮)) c p + k]? = some (offAt E p + (3 * k + 3)) ∧
      (𝐰𝐜)[compressedTurnBase (nTurns (𝐗) ws (𝐜𝐮)) c p + (2 * (portWordAt ws qp).length - 1 - k)]? =
        some (offAt E p + (3 * (2 * (portWordAt ws qp).length - 1 - k) + 3)) ∧
      ((compressedBase c p 0, (portWordAt ws qp).length - 1 - k), compressedTurnBase (nTurns (𝐗) ws (𝐜𝐮)) c p + k) ∈
        𝐓𝐬 ∧
      ((compressedBase c p 0, (portWordAt ws qp).length - 1 - k),
        compressedTurnBase (nTurns (𝐗) ws (𝐜𝐮)) c p + (2 * (portWordAt ws qp).length - 1 - k)) ∈ 𝐓𝐬 := by
  refine ⟨compressedSub_wordCoord hp hE (plusCap_wordCoords_getElem? X qp (by omega)),
    compressedSub_wordCoord hp hE (plusCap_wordCoords_getElem? X qp (by omega)), ?_, ?_⟩
  · have := compressedSub_turnLetter (X := 𝐗) (cu := 𝐜𝐮) (tab := plusTabTurns) hp
      (fun tb o => (plusCap_turnLetters_pair X qp hk tb o).1) 0 0
    simpa only [Nat.zero_add, Nat.add_zero] using this
  · have := compressedSub_turnLetter (X := 𝐗) (cu := 𝐜𝐮) (tab := plusTabTurns) hp
      (fun tb o => (plusCap_turnLetters_pair X qp hk tb o).2) 0 0
    simpa only [Nat.zero_add, Nat.add_zero] using this

include hE in

set_option maxHeartbeats 3000000 in
/-- **The two legs of a letter of a cap carry one name** (Lemma 14.52: the paired parts lie on the same runs): at a cap
standing at the position `p` of a text with one start per run, when the letter `(compressedBase c p 0, m-1-k)`
carrying the legs of its letter `k` is reached by a chain from the reader of a variable of the text, the names of the
runs at the coordinates `offAt E p + 3k + 3` and `offAt E p + 3(2m-1-k) + 3` are equal. -/
theorem plusCap_names_mirror (hone : PlusOneStart X ws c) (z : 𝒵) {p : List Step} {qp : ℕ × Bool}
    (hp : compressedSub c p = some (.cap qp)) {k : ℕ} (hk : k < (portWordAt ws qp).length)
    {a : ℕ × ℕ} {kv : ℕ} {s : List (FlowStep × Bool)} (ha : (a, kv) ∈ 𝐯𝐬)
    (hs : (𝐜𝐡) a s (compressedBase c p 0, (portWordAt ws qp).length - 1 - k)) :
    𝐡 (offAt E p + (3 * k + 3)) = 𝐡 (offAt E p + (3 * (2 * (portWordAt ws qp).length - 1 - k) + 3)) := by
  obtain ⟨hm, hm', hu, hu'⟩ := plusCap_turn_pair X (hE := hE) hp hk
  obtain ⟨hmt, ej⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨hnt, ej'⟩ := List.getElem?_eq_some_iff.mp hm'
  rw [← ej, ← ej']
  have e := plusHiddenName_move (hE := hE) (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, hE⟩))
    hone z hmt hnt ha hs hu hu' (p := []) rfl
  exact (Fin.ext e).symm

/-! ## At the pairing of a closing -/

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The legs of the cap of the pairing of a closing agree where its letters are reached from the readers of
variables** (Lemma 14.52, the hypothesis of `c ≠ 0` at the pairing of a closing, at the names `plusRouteHid` of the
runs): let a front be read off the labelling of the root at the coordinates of the pairing, the coordinates of the readers
of the cap of `w` (of the port `qp`) inserted after the first `|Lm|` coordinates `fr`; let the cap stand at the position
`p'` of the text with `offAt t.E p'` the coordinate of the cap in the expression of the pairing at `o`; let the readers at
the coordinates of the cap read its letters; and let every letter of the cap be reached by a chain from the reader of a
variable of the text, at one start per run. Then the part of the front at the cap has agreeing legs. -/
theorem plusClose_legsAgree_of_chains {r₀ : Record} (t : PlusClosedText X Cp r₀) (z : PlusTextTuple X r₀ t)
    {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks)
    {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (qp : ℕ × Bool)
    (eD : Expr (𝐔).signature pD (Lm ++ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
      portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨 ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ)
    (h : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (plusRouteHid X r₀ t) z)) tw
      (pairFront Lm.length fr (closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt (runWs X Cp r₀) qp) eD o)))
    (hfr : Lm.length ≤ fr.length)
    (hk : ∀ m (hm : m < ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
        portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).length),
      (Expr.kindIdx t.E).getD ((closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt (runWs X Cp r₀) qp) eD o).getD m 0) 0 =
        (((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨)[m]).succ)
    (hone : PlusOneStart X (runWs X Cp r₀) (runText X Cp r₀)) {p' : List Step}
    (hp : compressedSub (runText X Cp r₀) p' = some (.cap qp))
    (hoff : offAt t.E p' = Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o)
    (hch : ∀ k < (portWordAt (runWs X Cp r₀) qp).length, ∃ (a : ℕ × ℕ) (kv : ℕ) (s : List (FlowStep × Bool)),
      (a, kv) ∈ varLetters (runText X Cp r₀) 0 0 ∧
        LetterChainOK (runWs X Cp r₀) (plusPasses (runWs X Cp r₀)) (runText X Cp r₀) a s
          (compressedBase (runText X Cp r₀) p' 0, (portWordAt (runWs X Cp r₀) qp).length - 1 - k)) :
    LegsAgree K ρ ((portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
        portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).length) l) cb := by
  have hdl : (WordNode.dualWord (portWordAt (runWs X Cp r₀) qp)).length = (portWordAt (runWs X Cp r₀) qp).length := by simp [WordNode.dualWord]
  have hcc : ∀ i < 2 * (portWordAt (runWs X Cp r₀) qp).length, (closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt (runWs X Cp r₀) qp) eD o).getD i 0 = offAt t.E p' + (3 * i + 3) := by
    intro i hi
    unfold closeCoords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      readsSlots_getElem? _ i (by simp [hdl]; omega), Option.map_some, Option.getD_some, hoff]
    omega
  refine plusClose_legsAgree_of_pres X r₀ t (plusRouteHid X r₀ t) z K ρ l cb Lm Rm (portWordAt (runWs X Cp r₀) qp) eD o tw fr h hfr hk
    fun k hk' => ?_
  obtain ⟨a, kv, s, ha, hs⟩ := hch k hk'
  have hn := plusCap_names_mirror X (hE := t.hE) hone z hp hk' ha hs
  obtain ⟨hm, hm', -, -⟩ := plusCap_turn_pair X (hE := t.hE) hp hk'
  have hcapl : ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ (portWordAt (runWs X Cp r₀) qp)).map 𝐥𝐨).length = 2 * (portWordAt (runWs X Cp r₀) qp).length := by simp [hdl]; omega
  rw [hcc k (by omega), hcc _ (by omega)]
  -- both coordinates are turn coordinates off the variables, with reader kinds
  have hpres : ∀ i < 2 * (portWordAt (runWs X Cp r₀) qp).length, (wordCoords (runWs X Cp r₀) (𝐗) (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r₀)) (runText X Cp r₀))[compressedTurnBase (nTurns (𝐗) (runWs X Cp r₀) (𝐜𝐮)) (runText X Cp r₀) p' + i]? =
        some (offAt t.E p' + (3 * i + 3)) →
      plusRootPres (runWs X Cp r₀) t.hE (plusRouteHid X r₀ t) z (offAt t.E p' + (3 * i + 3)) =
        some (plusRouteHid X r₀ t z (offAt t.E p' + (3 * i + 3))) := by
    intro i hi hmi
    have hmem := List.mem_of_getElem? hmi
    have hnv : offAt t.E p' + (3 * i + 3) ∉ t.ps := wrapDisc_off_vars X (hE := t.hE) hmem
    have hki := hk i (by omega)
    rw [hcc i hi] at hki
    have hsome : (Expr.kindIdx t.E)[offAt t.E p' + (3 * i + 3)]? =
        some (((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ (portWordAt (runWs X Cp r₀) qp)).map 𝐥𝐨)[i]'(by omega)).succ := by
      rw [List.getD_eq_getElem?_getD] at hki
      cases hx : (Expr.kindIdx t.E)[offAt t.E p' + (3 * i + 3)]? with
      | none => rw [hx] at hki; exact absurd hki.symm (Fin.succ_ne_zero _)
      | some y => rw [hx] at hki; exact congrArg some hki
    refine plusRootPres_of_reader X r₀ t (plusRouteHid X r₀ t) z ?_ (kindAt_of_kindIdx (𝐓𝐋𝐔) hsome)
    rintro ⟨j, hj⟩
    exact hnv (hj ▸ List.get_mem _ _)
  rw [hpres k (by omega) hm, hpres _ (by omega) hm']
  exact congrArg some hn

set_option maxHeartbeats 4000000 in
/-- **The coordinate of the cap of the pairing of a closing**: where the expression of the pairing of a closing stands at
the position `p` and the coordinate `o` of an expression, its cap stands at the position `p` followed by `compR`,
`tens_r`, `tens_l`, at the coordinate `o` shifted past the disc `eD` and the identities of `Lm`. -/
theorem plusClose_offAt_cap {Z : Type} {u v : List (Fin (𝐔).letters)} {e : Expr (𝐔).signature u v}
    {lab : Z → Expr.Labels (𝐃).Perms (𝐫𝐝) e} {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters))
    (w : Word) (eD : Expr (𝐔).signature pD (Lm ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rm)))
    {lab' : Z → Expr.Labels (𝐃).Perms (𝐫𝐝) (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm w eD)} {r r' : 𝐇} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (h : DiscAt (𝐓𝐋𝐔).σ (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm w eD) lab' r e lab p W o r') :
    offAt e (p ++ [Step.compR, Step.tens_r, Step.tens_l]) =
      Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o := by
  rw [(h.offAt_append _).1]
  simp only [offAt, offAt_nil]
  omega

set_option maxHeartbeats 4000000 in
/-- **The legs of the cap of the pairing of a closing agree where its letters are linked to variables** (Lemma 14.52):
as `plusClose_legsAgree_of_chains`, every letter of the cap being linked to the letter of the reader of a variable of
the text (`VarLinked`). -/
theorem plusClose_legsAgree_of_linked {r₀ : Record} (t : PlusClosedText X Cp r₀) (z : PlusTextTuple X r₀ t)
    {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks)
    {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (qp : ℕ × Bool)
    (eD : Expr (𝐔).signature pD (Lm ++ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
      portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨 ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ)
    (h : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (plusRouteHid X r₀ t) z)) tw
      (pairFront Lm.length fr (closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt (runWs X Cp r₀) qp) eD o)))
    (hfr : Lm.length ≤ fr.length)
    (hk : ∀ m (hm : m < ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
        portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).length),
      (Expr.kindIdx t.E).getD ((closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt (runWs X Cp r₀) qp) eD o).getD m 0) 0 =
        (((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨)[m]).succ)
    (hone : PlusOneStart X (runWs X Cp r₀) (runText X Cp r₀)) {p' : List Step}
    (hp : compressedSub (runText X Cp r₀) p' = some (.cap qp))
    (hoff : offAt t.E p' = Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o)
    (hlink : ∀ k < (portWordAt (runWs X Cp r₀) qp).length,
      VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (runWs X Cp r₀) (runText X Cp r₀)
        (compressedBase (runText X Cp r₀) p' 0, (portWordAt (runWs X Cp r₀) qp).length - 1 - k)) :
    LegsAgree K ρ ((portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
        portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).length) l) cb := by
  refine plusClose_legsAgree_of_chains X t z K ρ l cb Lm Rm qp eD o tw fr h hfr hk hone hp hoff fun k hk' => ?_
  obtain ⟨x₀, v, hv, hl⟩ := hlink k hk'
  obtain ⟨s, hs⟩ := stepLinked_letterChain (P := plusDataAt X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
    (plusPasses (runWs X Cp r₀)) (runText X Cp r₀) hl
  exact ⟨x₀, v, s, hv, hs⟩

set_option maxHeartbeats 4000000 in
/-- **The cap of a pairing stands at the position of the pairing followed by `compR`, `tens_r`, `tens_l`** in the
flattened term: where a term has the pairing of the cap of the port `qp` at the position `p`, its flattening has the cap
`.cap qp` at the position `p ++ [compR, tens_r, tens_l]`. -/
theorem plusPair_compressedSub_cap (r₀ : Record)
    {tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {p : List Step}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hsub : tR.sub p = some ((Disc.pairing da Lw Y Rw pp).term (plusKinds (concreteCat X) r₀.program)))
    (hpp : pp.expr = .cap qp) :
    compressedSub (flatten (concreteCat X) r₀.program tR) (p ++ [Step.compR, Step.tens_r, Step.tens_l]) =
      some (.cap qp) := by
  rw [compressedSub_append _ (compressedSub_flatten hsub)]
  simp only [Disc.term, flatten, compressedSub]
  exact congrArg some hpp

end SymPlGH.Paper.Section14Record
