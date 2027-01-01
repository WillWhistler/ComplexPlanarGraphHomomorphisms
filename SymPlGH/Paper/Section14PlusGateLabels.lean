module

public import SymPlGH.Paper.Section14PlusKeyFrontVars
public import SymPlGH.Paper.Section14PlusDiscLabK

/-!
# The labels of a disc of the root read at a gate (proof of Lemma 14.36, Rule 2)

The labels of a disc standing in the closed expression (the restriction of the labelling of the root, `DiscAt`) are
the completion of the labels prescribed at its coordinates (`DiscAt.fillL`, `fillL_congr`): the codes of the text at
the variables among them, the names `hid` of the runs at the hidden readers among them, nothing elsewhere. On `Inv` the
name of the run at a hidden reader is a slot whose global slot is the free label of a fixed word at a fixed start or
slot (`PlusHiddenNamed`). So the labels of a disc, in particular at the nodes of a gate, are a function of the codes of
the text at its variables and of the free labels of the names of the runs at its hidden readers
(`exists_plusGateNames`, `plusSubLab_eq_of_gate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Generic

variable {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- The twists of the occurrences of the text. -/
local notation "𝐎𝐓" => plusOccTwist (plusX X R ex) ws hE
/-- The sort permutations of the twists of the occurrences. -/
local notation "𝐏𝐈" => fun g => plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)
/-- The permitted lists of the occurrences. -/
local notation "𝐆𝐆" => occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE
  (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)

variable (ws hE words dflt) in
/-- **Names of the runs at the hidden readers of a range of coordinates** `o, …, o + len - 1`: at every hidden reader `j`
of the range, of kind `x`, the code `hid z j` is, on `Inv`, a slot of `x` whose global slot is the free label of the
name `names j`. -/
def PlusGateNames (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (o len : ℕ)
    (names : ℕ → FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
      ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot)) : Prop :=
  ∀ j, o ≤ j → j < o + len → j ∉ ps → ∀ x : Fin (plusTDatum X R ex).letters, (𝐓𝐋𝐔).kindAt 1 E j = .reader x →
    ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      ∃ i : Fin ((plusTDatum X R ex).readerCount x), (hid z j).val = i.val ∧
        (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ =
          (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel (names j).1 (names j).2 dflt z

/-- **The names of the runs exist at every range inside the closed expression** (Lemma 14.47, `PlusHiddenNamed`). -/
theorem exists_plusGateNames (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid) (o len : ℕ) (hlen : o + len ≤ Expr.arity E)
    (nm₀ : FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
      ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot)) :
    ∃ names, PlusGateNames ws hE words dflt hid o len names := by
  classical
  have key : ∀ j, ∃ nm : FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
      ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
      o ≤ j → j < o + len → j ∉ ps → ∀ x : Fin (plusTDatum X R ex).letters, (𝐓𝐋𝐔).kindAt 1 E j = .reader x →
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          ∃ i : Fin ((plusTDatum X R ex).readerCount x), (hid z j).val = i.val ∧
            (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ =
              (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel nm.1 nm.2 dflt z := by
    intro j
    by_cases hc : o ≤ j ∧ j < o + len ∧ j ∉ ps ∧ ∃ x, (𝐓𝐋𝐔).kindAt 1 E j = .reader x
    · obtain ⟨h1, h2, h3, x, hx⟩ := hc
      obtain ⟨W, s, hs⟩ := hh j (by omega) h3 x hx
      refine ⟨(W, s), fun _ _ _ x' hx' z hz => ?_⟩
      rw [hx] at hx'
      cases hx'
      exact hs z hz
    · exact ⟨nm₀, fun h1 h2 h3 x hx => absurd ⟨h1, h2, h3, x, hx⟩ hc⟩
  choose names hnames using key
  exact ⟨names, fun j h1 h2 h3 x hx z hz => hnames j h1 h2 h3 x hx z hz⟩

set_option maxHeartbeats 4000000 in
/-- **The labels of a disc of the root are a function of the codes at its variables and of the free labels of the
names of the runs at its hidden readers** (Lemmas 14.47, 14.55): at two tuples of `Inv` with the same codes at the
variables among the coordinates of the disc and the same free labels of the names at its hidden readers, the labels
of the disc agree. -/
theorem plusSubLab_eq_of_gate (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {u' v' : List (Fin (plusRD X R ex).letters)} {e' : Expr (plusRD X R ex).signature u' v'}
    {lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'} {p : List Step}
    {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E (plusRootLab ws hE hid) p W o r')
    {names : ℕ → FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
      ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot)}
    (hN : PlusGateNames ws hE words dflt hid o (Expr.arity e') names) {z z' : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) (hz' : plusInv (le_refl _) (plusX X R ex) ws hE words z')
    (hvar : ∀ j : Fin ps.length, o ≤ ps.get j → ps.get j < o + Expr.arity e' →
      plusCodes ws hE z j = plusCodes ws hE z' j)
    (hfree : ∀ j, o ≤ j → j < o + Expr.arity e' → j ∉ ps → (∃ x, (𝐓𝐋𝐔).kindAt 1 E j = .reader x) →
      (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel (names j).1 (names j).2 dflt z =
        (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel (names j).1 (names j).2 dflt z') :
    lab' z = lab' z' := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  subst hl
  refine fillL_congr (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex)) (plusRD_readerCount_pos X R ex) (plusAct X R ex)
    _ _ r' e' fun i hi => ?_
  unfold plusRootPres
  by_cases hsel : ∃ j : Fin ps.length, ps.get j = i + o
  · rw [dite_eq_left_of_eq_true (eq_true hsel), dite_eq_left_of_eq_true (eq_true hsel)]
    have hj := Classical.choose_spec hsel
    rw [hvar _ (by omega) (by omega)]
  · rw [dite_eq_right_of_eq_false (eq_false hsel), dite_eq_right_of_eq_false (eq_false hsel)]
    by_cases hrd : ∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + o) = .reader x
    · simp only [hrd, ↓reduceIte]
      obtain ⟨x, hx⟩ := hrd
      have hnp : i + o ∉ ps := by rwa [← exists_get_iff_mem]
      obtain ⟨a, ha, hga⟩ := hN (i + o) (by omega) (by omega) hnp x hx z hz
      obtain ⟨a', ha', hga'⟩ := hN (i + o) (by omega) (by omega) hnp x hx z' hz'
      have hf := hfree (i + o) (by omega) (by omega) hnp ⟨x, hx⟩
      rw [← hga, ← hga'] at hf
      have hinj := (plusTDatum X R ex).globalSlot_injective hf
      have hval : ((plusTDatum X R ex).readerSlot x a).val = ((plusTDatum X R ex).readerSlot x a').val := by
        rw [eq_of_heq (Sigma.mk.inj_iff.mp hinj).2]
      have haa : a.val = a'.val := hval
      congr 1
      exact Fin.ext (by rw [ha, ha', haa])
    · simp only [hrd, ↓reduceIte]

end Generic

end SymPlGH.Paper.Section14Record
