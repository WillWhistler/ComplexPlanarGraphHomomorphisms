module

public import SymPlGH.Paper.Section14PlusWrapColourFree
public import SymPlGH.Paper.Section14PlusKeyInnerVals
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2

/-!
# The value of the key of a wrap by one letter (proof of Lemma 14.36, Rule 2)

At a key whose disc is a wrap by one old letter `x` with the empty port, the expression of the key is the wrap
`plusWrap1E x ed` round the expansion `ed` of the wrapped disc (`plusWrap1_expand`), and no reader of its gate lies at
a colour turn (`plusKey_wrap1_colourFree`). So, with the colour summands summed, the value of the key at the labels a
tuple names is the station row of `plusWrap1EM x ed'` (Lemma 14.51), `ed'` the expansion of the wrapped disc with its
readers at the colour turns replaced, at the labels of the key carried to the wrap round `ed'` (`plusWrap1Labs`) and at
the front numbers of the key split at the two ends of the letter (`plusKeyDiscSum_wrap1_val`).

* `plusWrap1Labs`, `dropLab_plusWrap1E_heq`: the labels of the wrap with the readers of the wrapped disc replaced;
* `plus_stationRow_heq`: station rows along an equality of expressions and labels;
* `frontOfNums_wrap`: the numbers of the front of a wrap split at the two ends of the letter;
* `plusKeyDiscSum_wrap1_val`: **the value of the key of a wrap by one letter as a station row of `plusWrap1EM`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Generic

open SymPlGH.Evaluation.Odd.Record

theorem heq_triple_mk {α β β' γ γ' : Type} (a : α) {b : β} {b' : β'} {c : γ} {c' : γ'} (hb : HEq b b')
    (hc : HEq c c') : HEq (a, b, c) (a, b', c') := by
  cases hb; cases hc; rfl

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **No label is changed by `dropLab` when `Q` is false at every reader slot of the expression.** -/
theorem dropLab_heq_of_readSlots_false : ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e), (∀ p ∈ readSlots e, Q p = false) → HEq (dropLab Q e ℓ) ℓ
  | _, _, _, .coupon _, _, _ => HEq.rfl
  | _, _, _, .id _, _, _ => HEq.rfl
  | Q, _, _, .read a, ℓ, h => by
      change HEq (readOrIdLab (Q 1) a ℓ) ℓ
      have h1 : Q 1 = false := h 1 (List.mem_singleton_self _)
      revert ℓ
      rw [h1]
      intro ℓ
      exact HEq.rfl
  | Q, _, _, .comp f g, ℓ, h =>
      heq_triple_mk ℓ.1
        (dropLab_heq_of_readSlots_false _ f ℓ.2.1 (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
        (dropLab_heq_of_readSlots_false _ g ℓ.2.2 (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp))))
  | Q, _, _, .tensor f g, ℓ, h =>
      heq_triple_mk ℓ.1
        (dropLab_heq_of_readSlots_false _ f ℓ.2.1 (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
        (dropLab_heq_of_readSlots_false _ g ℓ.2.2 (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp))))

end Generic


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


/-! ## The labels of the wrap with the readers of the wrapped disc replaced -/

/-- **The labels of the wrap round `ed` with the readers of `ed` at `Q` replaced**: the labels of the gate and of the
identities kept, those of `ed` read down. -/
def plusWrap1Labs (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) (Q : ℕ → Bool)
    (ℓ : Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed)) :
    Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x (dropReads Q ed)) :=
  (ℓ.1, ℓ.2.1, (ℓ.2.2.1, ℓ.2.2.2.1, (ℓ.2.2.2.2.1, ℓ.2.2.2.2.2.1,
    (ℓ.2.2.2.2.2.2.1, dropLab Q ed ℓ.2.2.2.2.2.2.2.1, ℓ.2.2.2.2.2.2.2.2))))

theorem heq_dropLab_fun {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels G readers e) {Q Q' : ℕ → Bool} (h : Q = Q') :
    HEq (dropLab Q e ℓ) (dropLab Q' e ℓ) := by
  subst h
  rfl

set_option maxHeartbeats 4000000 in
/-- **The labels of the wrap read down at `Q` are those of `plusWrap1Labs`**, when `Q` misses the readers of the
gate: the wrap round `ed` with the readers at the shifted coordinates replaced. -/
theorem dropLab_plusWrap1E_heq (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
    (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)),
      Q (i + 1) = false)
    (ℓ : Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed)) :
    dropReads Q (plusWrap1E X (routeTyping X) (concExtra X) x ed) =
        plusWrap1E X (routeTyping X) (concExtra X) x (dropReads (fun i => Q (i + wrap1Off X x)) ed) ∧
      HEq (dropLab Q (plusWrap1E X (routeTyping X) (concExtra X) x ed) ℓ)
        (plusWrap1Labs X x ed (fun i => Q (i + wrap1Off X x)) ℓ) := by
  have hF : (fun i => Q ((((i + 1) + 2) + 4) + (1 + Expr.arity (Expr.tensor (Expr.id (S := (𝐔).signature) [])
      (plusRC X (routeTyping X) (concExtra X) x))))) = fun i => Q (i + wrap1Off X x) := by
    funext i
    show Q _ = Q (i + (8 + _))
    generalize Expr.arity (Expr.tensor (Expr.id (S := (𝐔).signature) [])
      (plusRC X (routeTyping X) (concExtra X) x)) = A
    congr 1
    omega
  have hg : dropReads (fun i => Q (i + 1))
      (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)) =
      Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x) :=
    dropReads_eq_self_of_readSlots _ _ hQ
  have hgl := dropLab_heq_of_readSlots_false (fun i => Q (i + 1))
    (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)) ℓ.2.1 hQ
  suffices H : ∀ F : ℕ → Bool, (fun i => Q ((((i + 1) + 2) + 4) + (1 + Expr.arity (Expr.tensor
      (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x))))) = F →
      dropReads Q (plusWrap1E X (routeTyping X) (concExtra X) x ed) =
        plusWrap1E X (routeTyping X) (concExtra X) x (dropReads F ed) ∧
      HEq (dropLab Q (plusWrap1E X (routeTyping X) (concExtra X) x ed) ℓ) (plusWrap1Labs X x ed F ℓ) from H _ hF
  intro F hF'
  subst hF'
  refine ⟨?_, ?_⟩
  · change Evaluation.Odd.Record.Expr.comp (dropReads _ _) (Evaluation.Odd.Record.Expr.comp (dropReads _ _)
      (Evaluation.Odd.Record.Expr.tensor (dropReads _ _)
        (Evaluation.Odd.Record.Expr.tensor (dropReads _ ed) (dropReads _ _)))) =
        Evaluation.Odd.Record.Expr.comp _ (Evaluation.Odd.Record.Expr.comp _
          (Evaluation.Odd.Record.Expr.tensor _ (Evaluation.Odd.Record.Expr.tensor _ _)))
    rw [hg]
    rfl
  · exact heq_triple_mk ℓ.1 hgl HEq.rfl

/-! ## Station rows and fronts -/

/-- The station rows along an equality of expressions with the same words and equal labels. -/
theorem plus_stationRow_heq {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') (ρ : Equiv.Perm 𝐕) (tw : TSel (𝐫𝐝))
    (hw : tw.letters = v) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e l) tw hw c =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e') ((𝐔).labelsToMirrors e' l') tw hw c := by
  subst h
  cases hl
  rfl

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- **The numbers of the front of a wrap split at the two ends of the letter**: the number of the left end, the
numbers of the front inside, and the number of the right end. -/
theorem frontOfNums_wrap {n : ℕ} {readers : Fin n → ℕ} (a b : Fin n) (vd : List (Fin n))
    (f : ℕ → ∀ a, Fin (readers a)) :
    frontOfNums ([a] ++ (vd ++ [b])) f =
      [⟨a, f 0 a⟩] ++ (frontOfNums vd (fun m => f (m + 1)) ++ [⟨b, f (vd.length + 1) b⟩]) := by
  rw [frontOfNums_append, frontOfNums_append]
  simp only [List.length_singleton, frontOfNums, Nat.zero_add]

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a wrap by one letter as a station row of the wrap** (Lemma 14.51, in Rule 2 of the
proof of Lemma 14.36): at a key whose disc is `.wrap [] [x] (.ident [x]) da` by one old letter, with the colour
summands summed, the data of the key are the wrap `plusWrap1E x ed` round the expansion `ed` of `da`, with labels
`lab`, standing at the position of the key at the coordinate `o`, no reader of the gate lying at a colour turn; and at
the labels a tuple names, the value of the key is the station row of `plusWrap1EM x ed'`, `ed'` the expansion `ed`
with its readers at the colour turns shifted by `o + wrap1Off x` replaced, at the labels `plusWrap1Labs` and at the
front numbers of the key split at the two ends of the letter. -/
theorem plusKeyDiscSum_wrap1_val {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    ∃ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) ∧
        DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
        (∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)),
          (𝐜𝐪 r₀) (i + 1 + o) = false) ∧
        (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t k (words := words)).val ℓ =
          stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
            (plusWrap1EM X (routeTyping X) (concExtra X) x (dropReads (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) ed))
            ((𝐔).labelsToMirrors _ (plusWrap1Labs X x ed (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) (lab z)))
            ([⟨𝐥𝐨 x, frZ r₀ t k z 0 (𝐥𝐨 x)⟩] ++ (frontOfNums vd (fun m => frZ r₀ t k z (m + 1)) ++
              [⟨𝐥𝐨 (dualLetter x), frZ r₀ t k z (vd.length + 1) (𝐥𝐨 (dualLetter x))⟩]))
            (wrapFront_letters (𝐫𝐝) _ _ _ _ _ (frontOfNums_letters _ _)) k.2.2.2 := by
  obtain ⟨vd, ed, pd, hD, hE, hfree, -⟩ :=
    plusKey_wrap1_colourFree X (hid r₀ t) hk hold hx hx' hex.choose hex.choose_spec
  rw [plusKeyDiscSum_val_of X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) hex hz]
  have hsp := hex.choose_spec
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE hfree
  cases hE
  obtain ⟨he, hl⟩ := dropLab_plusWrap1E_heq X x ed (fun i => (𝐜𝐪 r₀) (i + dob)) hfree (dlab z)
  refine ⟨vd, ed, pd, dlab, dW, dob, hD, hsp.2, hfree, ?_⟩
  refine (plus_stationRow_heq X he _ _ hl _ _ _ _).trans ?_
  exact stationRow_front_congr X _ _ (frontOfNums_wrap _ _ vd _) _ _ _

end SymPlGH.Paper.Section14Record
