module

public import SymPlGH.Paper.Section14PlusC3PairVal
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3BendPlus
public import SymPlGH.Paper.Section14PlusDetachedCrossing
public import SymPlGH.Paper.Section14DiscBitsBasic

/-!
# The value of the key of a bend (Lemma 14.52, Rule 3 of the fold of Lemma 14.36)

The disc of a bend is the cup of a string `X` of old letters; its term expands to the nested read cups of the letters
(`plus_toMirrors_cupPorts_heq`), and no reader of it lies at a colour turn. So the value of its key, with the colour
summands summed, is the value of the nested read cups at the numbers of its front: `κ` times the unit row of the empty
port, where `κ` is the constant of Lemma 14.52 when the numbers of the front are the numbers read by the readers of the
cups, and zero otherwise (`stationRow_readCupChain_rule3`). Where the numbers of the front are read at the coordinates
of the readers of the cups (`cupChainCoords`) and the two legs of every letter carry the same number, `κ ≠ 0`
(`plusKeyDiscSum_bend`).

* `cupChainCoords`: the coordinates of the readers of the nested read cups, in the order of the bend word;
* `readCupChainPos_eq_valsAt`: the slots read by the nested read cups are the values of their labels there;
* `agree_readCupChainPos_of_readAt`: numbers read at those coordinates agree with the slots of the readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open SymPlGH.Record.Direct (readsOn readsSlots)
open SymPlGH.Paper.Section14Record (valsAt labelVals LabShift labShift_comp_left labShift_comp_right
  labShift_tensor_left labShift_tensor_right length_labelVals TSelReadAt readsSlots_lt)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}

/-! ## The coordinates of the readers of the nested read cups -/

/-- The coordinates of the two readers of the read cup of a letter. -/
def cupCoords1 (a : Fin n) : List ℕ :=
  (readsSlots [K.dual a, a]).map (· + (1 + Expr.arity (Expr.comp (K.cupE a) (bendIdle K a))))

/-- **The coordinates of the readers of the nested read cups of a string**, in the order of its bend word: the first
reader of the outer letter, those of the inner string, the second reader of the outer letter. -/
def cupChainCoords : List (Fin n) → List ℕ
  | [] => []
  | [a] => cupCoords1 K a
  | a :: b :: W => ((cupCoords1 K a).getD 0 0 + 1) ::
      ((cupChainCoords (b :: W)).map
          (· + (1 + Expr.arity (plusCupE K a) + (1 + Expr.arity (Expr.id (S := S) [K.dual a])) + 1)) ++
        [(cupCoords1 K a).getD 1 0 + 1])

theorem length_cupCoords1 (a : Fin n) : (cupCoords1 K a).length = 2 := by
  simp [cupCoords1, readsSlots]

theorem length_cupChainCoords : ∀ U : List (Fin n), (cupChainCoords K U).length = (bendWord K U).length
  | [] => rfl
  | [a] => by rw [cupChainCoords, length_cupCoords1]; simp [bendWord]
  | a :: b :: W => by
      have ih := length_cupChainCoords (b :: W)
      rw [cupChainCoords]
      simp only [List.length_cons, List.length_append, List.length_map, ih, bendWord]
      simp

theorem cupCoords1_lt (a : Fin n) : ∀ j ∈ cupCoords1 K a, j < Expr.arity (plusCupE K a) := by
  intro j hj
  simp only [cupCoords1, List.mem_map] at hj
  obtain ⟨s, hs, rfl⟩ := hj
  have := readsSlots_lt (S := S) _ s hs
  change s + (1 + Expr.arity (Expr.comp (K.cupE a) (bendIdle K a))) <
    1 + Expr.arity (Expr.comp (K.cupE a) (bendIdle K a)) + Expr.arity (readsOn (S := S) [K.dual a, a])
  omega

theorem cupCoords1_getD_lt (a : Fin n) {k : ℕ} (hk : k < 2) :
    (cupCoords1 K a).getD k 0 < Expr.arity (plusCupE K a) := by
  refine cupCoords1_lt K a _ ?_
  rw [List.getD_eq_getElem _ _ (by rw [length_cupCoords1]; exact hk)]
  exact List.getElem_mem _

theorem getD_map_append_mid (f : ℕ → ℕ) (y : ℕ) {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    (L.map f ++ [y]).getD j 0 = f (L.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj), List.getElem?_map,
    List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rfl

theorem getD_map_append_last (f : ℕ → ℕ) (y : ℕ) (L : List ℕ) : (L.map f ++ [y]).getD L.length 0 = y := by
  simp [List.getD_eq_getElem?_getD]

/-- The coordinates of the readers of the nested read cups lie in the expression. -/
theorem cupChainCoords_lt : ∀ (U : List (Fin n)), ∀ j ∈ cupChainCoords K U, j < Expr.arity (readCupChain K U)
  | [], j, hj => by simp [cupChainCoords] at hj
  | [a], j, hj => cupCoords1_lt K a j hj
  | a :: b :: W, j, hj => by
      have h0 := cupCoords1_getD_lt K a (k := 0) (by omega)
      have h1 := cupCoords1_getD_lt K a (k := 1) (by omega)
      change j < 1 + Expr.arity (plusCupE K a) + (1 + Expr.arity (Expr.id (S := S) [K.dual a]) +
        (1 + Expr.arity (readCupChain K (b :: W)) + Expr.arity (Expr.id (S := S) [a])))
      simp only [cupChainCoords, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | ⟨x, hx, rfl⟩ | rfl
      · omega
      · have := cupChainCoords_lt (b :: W) x hx
        omega
      · omega

/-- **The slots of a layer of readers are the values of its labels at its read slots.** -/
theorem readsPosL_eq_valsAt : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w)) (k : ℕ),
    k < w.length → readsPosL readers w ℓ k = valsAt (readsOn (S := S) w) ℓ ((readsSlots w).getD k 0)
  | [], _, _, h => absurd h (by simp)
  | a :: w, ℓ, 0, _ => rfl
  | a :: w, ℓ, k + 1, h => by
      have hs : LabShift (readsOn (S := S) (a :: w)) ℓ (1 + 2) (readsOn (S := S) w) ℓ.2.2 :=
        labShift_tensor_right (Expr.read (S := S) a) (readsOn (S := S) w) ℓ
      have hk : k < w.length := by simpa using h
      have hkl : k < (readsSlots w).length := by rw [SymPlGH.Record.Direct.length_readsSlots]; exact hk
      have hsl : (readsSlots w).getD k 0 < Expr.arity (readsOn (S := S) w) := by
        refine readsSlots_lt w _ ?_
        rw [List.getD_eq_getElem _ _ hkl]
        exact List.getElem_mem _
      change readsPosL readers w ℓ.2.2 k = _
      rw [readsPosL_eq_valsAt w ℓ.2.2 k hk, ← hs.2 _ hsl]
      congr 1
      simp only [readsSlots, List.getD_cons_succ]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]

theorem cupCoords1_readsPos (a : Fin n) (μ : Expr.Labels R.Perms readers (plusCupE K a)) (k : ℕ) (hk : k < 2) :
    readsPosL readers [K.dual a, a] μ.2.2 k = valsAt (plusCupE K a) μ ((cupCoords1 K a).getD k 0) := by
  have hs := labShift_comp_right (Expr.comp (K.cupE a) (bendIdle K a)) (readsOn (S := S) [K.dual a, a]) μ
  have hkl : k < (readsSlots [K.dual a, a]).length := by simp [readsSlots]; omega
  have hsl : (readsSlots [K.dual a, a]).getD k 0 < Expr.arity (readsOn (S := S) [K.dual a, a]) := by
    refine readsSlots_lt _ _ ?_
    rw [List.getD_eq_getElem _ _ hkl]
    exact List.getElem_mem _
  rw [readsPosL_eq_valsAt [K.dual a, a] μ.2.2 k (by simp; omega), ← hs.2 _ hsl]
  congr 1
  unfold cupCoords1
  rw [List.getD_eq_getElem _ _ hkl, List.getD_eq_getElem _ _ (by simpa using hkl), List.getElem_map]

/-- **The slots read by the nested read cups are the values of their labels at `cupChainCoords`.** -/
theorem readCupChainPos_eq_valsAt : ∀ (U : List (Fin n)) (μ : Expr.Labels R.Perms readers (readCupChain K U))
    (k : ℕ), k < (bendWord K U).length →
    readCupChainPos K U μ k = valsAt (readCupChain K U) μ ((cupChainCoords K U).getD k 0)
  | [], _, _, h => absurd h (by simp [bendWord])
  | [a], μ, k, h => cupCoords1_readsPos K a μ k (by simpa [bendWord] using h)
  | a :: b :: W, μ, k, h => by
      have hc1 := labShift_comp_left (plusCupE K a)
        (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (readCupChain K (b :: W)) (Expr.id [a]))) μ
      have hlen : (bendWord K (a :: b :: W)).length = (bendWord K (b :: W)).length + 2 := by
        simp [bendWord]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have e0 : readCupChainPos K (a :: b :: W) μ 0 = readsPosL readers [K.dual a, a] μ.2.1.2.2 0 := by
          simp only [readCupChainPos, ↓reduceIte]
        rw [e0, cupCoords1_readsPos K a μ.2.1 0 (by omega), ← hc1.2 _ (cupCoords1_getD_lt K a (by omega))]
        rfl
      rcases Nat.lt_or_ge k ((bendWord K (b :: W)).length + 1) with hkm | hke
      · -- an inner reader
        have em : readCupChainPos K (a :: b :: W) μ k =
            readCupChainPos K (b :: W) μ.2.2.2.2.2.1 (k - 1) := by
          simp only [readCupChainPos, Nat.pos_iff_ne_zero.mp hk0, ↓reduceIte,
            show k ≤ (bendWord K (b :: W)).length by omega]
        have hr1 := labShift_comp_right (plusCupE K a)
          (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (readCupChain K (b :: W)) (Expr.id [a]))) μ
        have hr2 := labShift_tensor_right (Expr.id (S := S) [K.dual a])
          (Expr.tensor (readCupChain K (b :: W)) (Expr.id [a])) μ.2.2
        have hr3 := labShift_tensor_left (readCupChain K (b :: W)) (Expr.id (S := S) [a]) μ.2.2.2.2
        have hsh := (hr1.trans hr2).trans hr3
        have hk1 : k - 1 < (cupChainCoords K (b :: W)).length := by
          rw [length_cupChainCoords]; omega
        have hlt : (cupChainCoords K (b :: W)).getD (k - 1) 0 < Expr.arity (readCupChain K (b :: W)) :=
          cupChainCoords_lt K (b :: W) _ (by rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem _)
        rw [em, readCupChainPos_eq_valsAt (b :: W) μ.2.2.2.2.2.1 (k - 1) (by omega), ← hsh.2 _ hlt]
        congr 1
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [cupChainCoords, List.getD_cons_succ, Nat.add_sub_cancel]
        simp only [Nat.add_sub_cancel] at hk1
        rw [getD_map_append_mid _ _ hk1]
        omega
      · -- the second reader of the outer letter
        have hk : k = (bendWord K (b :: W)).length + 1 := by omega
        subst hk
        have ee : readCupChainPos K (a :: b :: W) μ ((bendWord K (b :: W)).length + 1) =
            readsPosL readers [K.dual a, a] μ.2.1.2.2 1 := by
          simp only [readCupChainPos, Nat.add_one_ne_zero, ↓reduceIte, Nat.not_succ_le_self]
        rw [ee, cupCoords1_readsPos K a μ.2.1 1 (by omega), ← hc1.2 _ (cupCoords1_getD_lt K a (by omega))]
        congr 1
        simp only [cupChainCoords, List.getD_cons_succ]
        rw [← length_cupChainCoords K (b :: W), getD_map_append_last]

/-- **Numbers read at the coordinates of the readers of the nested read cups agree with the slots of the readers.** -/
theorem agree_readCupChainPos_of_readAt (U : List (Fin n)) (μ : Expr.Labels R.Perms readers (readCupChain K U))
    (tw : TSel readers) (h : TSelReadAt (valsAt (readCupChain K U) μ) tw (cupChainCoords K U)) (l : H) :
    R.Agree (T.word (bendWord K U) l) tw.pos (readCupChainPos K U μ) := by
  intro k hk
  have hk' : k < (bendWord K U).length := by
    have : (T.word (bendWord K U) l).length = (bendWord K U).length := word_length_eq T _ l
    omega
  rw [readCupChainPos_eq_valsAt K U μ k hk']
  have hkc : k < (cupChainCoords K U).length := by rw [length_cupChainCoords]; exact hk'
  unfold TSel.pos
  have e := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_map] at e
  rw [e, List.getElem?_eq_getElem hkc, Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ hkc]
where
  word_length_eq (T : LiftedLetters R n H) : ∀ (w : List (Fin n)) (l : H), (T.word w l).length = w.length
    | [], _ => rfl
    | _ :: w, l => by simp [LiftedLetters.word, word_length_eq T w]

/-- The letters read by the nested read cups are letters of the bend word. -/
theorem readLetters_readCupChain_mem : ∀ (U : List (Fin n)), ∀ a ∈ Expr.readLetters (readCupChain K U),
    a ∈ bendWord K U
  | [], a, ha => by simp [readCupChain, Expr.readLetters] at ha
  | [x], a, ha => by
      have hcc : ∀ {u v : List (Fin n)} (h1 : S.input (K.cup x) = u) (h2 : S.output (K.cup x) = v),
          Expr.readLetters (Expr.couponCast (K.cup x) h1 h2) = [] := by
        intro u v h1 h2
        subst h1 h2
        rfl
      have hc : Expr.readLetters (K.cupE x) = [] := hcc _ _
      change a ∈ Expr.readLetters (K.cupE x) ++ Expr.readLetters (bendIdle K x) ++
        Expr.readLetters (readsOn (S := S) [K.dual x, x]) at ha
      rw [hc, SymPlGH.Record.Direct.readLetters_readsOn] at ha
      simp [Expr.readLetters] at ha
      simp [bendWord]
      exact ha
  | x :: y :: W, a, ha => by
      change a ∈ Expr.readLetters (plusCupE K x) ++ (Expr.readLetters (Expr.id (S := S) [K.dual x]) ++
        (Expr.readLetters (readCupChain K (y :: W)) ++ Expr.readLetters (Expr.id (S := S) [x]))) at ha
      rw [bendWord]
      rcases List.mem_append.mp ha with ha | ha
      · have := readLetters_readCupChain_mem [x] a ha
        simp [bendWord] at this
        rcases this with rfl | rfl <;> simp
      · rcases List.mem_append.mp ha with ha | ha
        · simp [Expr.readLetters] at ha
        rcases List.mem_append.mp ha with ha | ha
        · have := readLetters_readCupChain_mem (y :: W) a ha
          simp [this]
        · simp [Expr.readLetters] at ha

end SymPlGH.Paper.StepsDiscs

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
  (runWs X Cp r₀) (runText X Cp r₀)



/-- **An expression carried along an equality of its words and a heterogeneous equality** keeps its station rows, its
consistency and the values of its labels, at the carried labels. -/
theorem plus_chain_transport {v v' : List (Fin (𝐔).letters)} (E : Expr (𝐔).withMirrors.signature [] v)
    (E' : Expr (𝐔).withMirrors.signature [] v') (hv : v = v') (h : HEq E E') (μ : Expr.Labels 𝐏 (𝐫𝐝) E) :
    ∃ μ' : Expr.Labels 𝐏 (𝐫𝐝) E',
      (∀ (ρ : Equiv.Perm 𝐕) (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) (hw' : tw.letters = v') (c : Fin (𝐌).blocks),
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ E μ tw hw c =
          stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ E' μ' tw hw' c) ∧
      (∀ ρ : Equiv.Perm 𝐕,
        (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ E μ →
        (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ E' μ') ∧
      valsAt E μ = valsAt E' μ' ∧ Expr.arity E = Expr.arity E' := by
  subst hv
  cases h
  exact ⟨μ, fun _ _ _ _ _ => rfl, fun _ h => h, rfl, rfl⟩

theorem plus_readLetters_heq {v v' : List (Fin (𝐔).letters)} (E : Expr (𝐔).withMirrors.signature [] v)
    (E' : Expr (𝐔).withMirrors.signature [] v') (hv : v = v') (h : HEq E E') :
    Expr.readLetters E = Expr.readLetters E' := by
  subst hv
  cases h
  rfl

set_option maxHeartbeats 4000000 in
/-- **The expansion of the cup of the leaf ports of a listed string of `D⁺`**, read in the signature with mirrors, is the
nested read cups at the datum letters of the duals of its letters, the empty string included. -/
theorem plus_toMirrors_cupPorts_heq_all (ws : WordProgram) (Xw : Word) (hl : (concreteCat X).Listed Xw)
    (E : Σ u v, Expr (𝐔).signature u v) (ps : List ℕ)
    (h : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram ws)
      ((concreteCat X).cupPorts ws (Section14Composite.leafPorts (concreteCat X) ws Xw)) = some (E, ps)) :
    E.1 = [] ∧ E.2.1 = (Xw ++ WordNode.dualWord Xw).map 𝐥𝐨 ∧
      HEq ((𝐔).toMirrors E.2.2)
        (readCupChain (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) := by
  rcases eq_or_ne Xw [] with rfl | hX
  · obtain ⟨u, v, e⟩ := E
    obtain ⟨hu, hv, he, -⟩ := inv_identity (concreteCat X) ws h
    rw [portWordAt_emptyAddr] at hu hv he
    simp only [List.map_nil] at hu hv he
    subst hu hv
    have e0 := eq_of_heq he
    subst e0
    exact ⟨rfl, rfl, HEq.rfl⟩
  · exact plus_toMirrors_cupPorts_heq X (routeTyping X) (concExtra X) (concreteCat X) ws Xw hl hX E ps h

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend** (Lemma 14.52, Rule 3 of the fold of Lemma 14.36): at a key whose disc is the bend
`.bend Xw` of a string of old letters, with the colour summands summed, when the labels of the key are
consistent at its lift and the letters of its front are lines, the value of the key is `κ` times the unit row of the
empty port at its block; `κ ≠ 0` when the numbers of the front of the key are read at the coordinates of the readers
of the nested read cups of the bend (`cupChainCoords`, at the coordinate of the key) and the two legs of every letter
carry the same number. -/
theorem plusKeyDiscSum_bend {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (concreteCat X).oldNames)
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))))
    (hline : ∀ a ∈ hex.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    ∃ κ : (routeLetters X).K.K,
      (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t k (words := words)).val ℓ =
        κ • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          (routeLetters X).K.K) [] rfl k.2.2.2 ∧
      (TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
          (frontOfNums hex.choose.v (frZ r₀ t k z))
          ((cupChainCoords (plusLoopCaps X (routeTyping X) (concExtra X))
            (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + hex.choose.o)) →
        LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X)) k.2.2.1 (Xw.map fun x => 𝐥𝐨 (dualLetter x))
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums hex.choose.v (frZ r₀ t k z))
            (leftLift (𝐓𝐋𝐔).σ hex.choose.v k.2.2.1)) k.2.2.2 → κ ≠ 0) := by
  rw [plusKeyDiscSum_val_of X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) hex hz]
  have hsp := hex.choose_spec
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  rw [hk] at hdk
  have hpl : (concreteCat X).Listed (Xw ++ WordNode.dualWord Xw) :=
    (hdk.1 ((plusKinds (concreteCat X) r₀.program).cup Xw) (by simp [Disc.term, Term.parts])).2.2
  have hlist : (concreteCat X).Listed Xw := fun a ha => hpl a (List.mem_append_left _ ha)
  have he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Xw)) =
        some (⟨du, dv, de⟩, dps) := by
    have h1 := hsp.1
    change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at h1
    rw [hk] at h1
    exact h1
  obtain ⟨hu, hv, hheq⟩ := plus_toMirrors_cupPorts_heq_all X r₀.program Xw hlist _ _ he
  simp only at hu hv hheq
  subst hu hv
  have hbw : bendWord (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)) =
      (Xw ++ WordNode.dualWord Xw).map 𝐥𝐨 :=
    bendWord_lo_dual (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐡𝐝) (plusLoopCaps X (routeTyping X) (concExtra X)) (fun _ => rfl)
      (fun b => EvenDatumCore.dualAt_dualAt b) Xw
  -- no reader of the bend lies at a colour turn
  have hdisc := DiscAt.kindIdx_getD hsp.2
  have hfree : ∀ i ∈ readSlots de, (fun i => (𝐜𝐪 r₀) (i + dob)) i = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have hmem : a ∈ (Xw ++ dualStr (𝐊 r₀) Xw).map 𝐥𝐨 := by
      rw [dualStr_eq, ← hbw]
      refine readLetters_readCupChain_mem (plusLoopCaps X (routeTyping X) (concExtra X)) _ a ?_
      have hm : a ∈ Expr.readLetters ((𝐔).toMirrors de) :=
        (congrArg (fun l => a ∈ l) (readLetters_mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx de)).mpr
          (List.mem_of_getElem? ha)
      exact (congrArg (fun l => a ∈ l) (plus_readLetters_heq X _ _ hbw.symm hheq)).mp hm
    have hlt : i < Expr.arity de := readSlots_lt de i hi
    refine plusColourCoords_false_of_kind X t (by rw [dualStr_eq]; exact hpl) hold hmem ?_
    rw [hdisc.2 _ hlt]
    exact hka
  -- the labels with the readers at the colour turns replaced are the labels
  obtain ⟨μ₀, hμ₀, hrow₀⟩ := plus_stationRow_eq_expr X (dropReads_eq_self_of_readSlots _ de hfree)
    (dropLab (fun i => (𝐜𝐪 r₀) (i + dob)) de (dlab z))
  have hc₀ := plus_consistent_eq_expr X (dropReads_eq_self_of_readSlots _ de hfree) _ μ₀ hμ₀ _ hcons
  have hμe : μ₀ = dlab z := eq_of_heq (hμ₀.symm.trans (dropLab_heq_self_of_readSlots _ de (dlab z) hfree))
  subst hμe
  -- the expression is the nested read cups
  obtain ⟨μ, hrow, hcc, hvals, har⟩ := plus_chain_transport X ((𝐔).toMirrors de)
    (readCupChain (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) hbw.symm
    hheq ((𝐔).labelsToMirrors de (dlab z))
  have hw : (frontOfNums ((Xw ++ WordNode.dualWord Xw).map 𝐥𝐨) (frZ r₀ t k z)).letters =
      bendWord (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)) := by
    rw [frontOfNums_letters, hbw]
  have hl : ∀ a ∈ bendWord (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)),
      ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a) := by
    rw [hbw]; exact hline
  have hR3 := stationRow_readCupChain_rule3 (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐌𝐋)
    (lemma_14_52_printed X (routeTyping X) (concExtra X)).1 (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 _ μ (hcc _ hc₀) _ hw hl k.2.2.2
  refine ⟨_, (hrow₀ _ _ _ _).trans ((hrow _ _ _ hw _).trans hR3), fun hR hL => ?_⟩
  have hag : (𝐓𝐃).Agree ((𝐓𝐋𝐔).word (bendWord (plusLoopCaps X (routeTyping X) (concExtra X))
        (Xw.map fun x => 𝐥𝐨 (dualLetter x))) (leftLift (𝐓𝐋𝐔).σ (bendWord (plusLoopCaps X (routeTyping X) (concExtra X))
          (Xw.map fun x => 𝐥𝐨 (dualLetter x))) k.2.2.1))
      (frontOfNums ((Xw ++ WordNode.dualWord Xw).map 𝐥𝐨) (frZ r₀ t k z)).pos
      (readCupChainPos (plusLoopCaps X (routeTyping X) (concExtra X)) (Xw.map fun x => 𝐥𝐨 (dualLetter x)) μ) := by
    refine agree_readCupChainPos_of_readAt _ _ μ _ ?_ _
    unfold TSelReadAt at hR ⊢
    rw [hR, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' := cupChainCoords_lt _ _ j hj
    have hj2 : j < Expr.arity ((𝐔).toMirrors de) := lt_of_lt_of_eq hj' har.symm
    have hj'' : j < Expr.arity de := lt_of_lt_of_eq hj2 (mapSig_arity _ _ _ de)
    show valsAt t.E _ (j + dob) = _
    refine ((hsp.2.labShift z).2 j hj'').trans (Eq.trans ?_ (congrFun hvals j))
    exact congrArg (fun l => l.getD j 0) (labelVals_labelsMap _ _ _ de (dlab z)).symm
  simp only [hag, ↓reduceIte]
  refine ((lemma_14_52_printed X (routeTyping X) (concExtra X)).1.2.1 k.2.2.1 _ _ hw hl k.2.2.2).2.2.2 ?_
  convert hL using 4

end SymPlGH.Paper.Section14Record
