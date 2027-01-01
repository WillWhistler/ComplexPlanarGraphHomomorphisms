module

public import SymPlGH.Paper.Section14PlusWrapGateNames
public import SymPlGH.Paper.Section14PlusFoldLabelsWords

/-!
# The names of the runs at the readers of the root as labels of the fold (Lemma 14.36, by Lemma 14.54 (ML3))

On `Inv` the name `hid z j` of the run at a reader `j` of the root off the variables of the text is a slot of the
reader whose global slot is the free label of a fixed word at a fixed start or slot (`PlusHiddenNamed`); the free
labels commute with `φ` on `Inv` (Lemma 14.54 (ML3)) and the global slots are distinct. So the name at a reader is a
label congruence of `φ` on `Inv` (`plusHid_congruent`), and so is the code of the names at a list of readers
(`plusHidLab`, `plusHidLab_congruent`): the name of a given letter at a given occurrence, a map with boundedly many
values, read as a label of the fold. A disc of the root without variables of the text has the same labels at two
tuples of `Inv` with the same names at its readers (`plusSubLab_eq_of_hidLab`); so the gate of a wrap has the same
labels at two tuples with the same names at the readers of its two arms (`plusWrap1_gate_of_names`,
`plusWrapP_gate_of_names`), the datum of the map `Ω` besides the list of the wrapped disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Core

/-! ## Codes of label congruences -/

section Codes

variable {D Q : Type*} {n : ℕ} {op : D → D → D → D} {P : (Fin n → D) → Prop}

/-- **The code of a tuple of label congruences is a label congruence.** -/
theorem labelCongruence_finTupleCode {m d r : ℕ} (h : d ^ m ≤ r) (f : Fin m → (Fin n → D) → Fin d)
    (hf : ∀ i, LabelCongruence op P (f i)) : LabelCongruence op P (fun a => finTupleCode h fun i => f i a) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have g : ∀ {x x' : Fin n → D}, finTupleCode h (fun i => f i x) = finTupleCode h (fun i => f i x') →
      ∀ i, f i x = f i x' := fun e i => congrFun (finTupleCode_injective h e) i
  exact congrArg (finTupleCode h) (funext fun i => hf i a b c a' b' c' ha hb hc ha' hb' hc' (g e₁ i) (g e₂ i) (g e₃ i))

/-- **The pair of two label congruences is a label congruence.** -/
theorem labelCongruence_pair {Q' : Type*} {l : (Fin n → D) → Q} {l' : (Fin n → D) → Q'}
    (h : LabelCongruence op P l) (h' : LabelCongruence op P l') :
    LabelCongruence op P (fun a => (l a, l' a)) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  simp only [Prod.mk.injEq] at e₁ e₂ e₃ ⊢
  exact ⟨h a b c a' b' c' ha hb hc ha' hb' hc' e₁.1 e₂.1 e₃.1, h' a b c a' b' c' ha hb hc ha' hb' hc' e₁.2 e₂.2 e₃.2⟩

end Codes

section Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}
  {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth}

/-- **Off the readers of the root, or at the variables of the text, the name is read as nothing**: the readers at
which the name of the run is a label of the fold. -/
def PlusHidReader (E : Expr (plusRD X R ex).signature [] []) (ps : List ℕ) (j : ℕ) : Prop :=
  j < Expr.arity E ∧ j ∉ ps ∧ ∃ x, (𝐓𝐋𝐔).kindAt 1 E j = .reader x

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a reader off the variables of the text is a label congruence of `φ` on `Inv`** (Lemma
14.54 (ML3)): its global slot is the free label of a fixed word at a fixed start or slot, which commutes with `φ` on
`Inv`, and the global slots of the slots of the reader are distinct. -/
theorem plusHid_congruent (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (hid : 𝒵 → ℕ → Fin 𝐝) (hh : PlusHiddenNamed ws hE words dflt hid) {j : ℕ} (hj : PlusHidReader E ps j) :
    LabelCongruence op (plusInv (le_refl _) (plusX X R ex) ws hE words) (fun z => hid z j) := by
  obtain ⟨hjE, hjp, x, hx⟩ := hj
  obtain ⟨W, s, hs⟩ := hh j hjE hjp x hx
  -- the name is read off the free label
  have key : ∀ {z z' : 𝒵}, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' →
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z =
        (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z' ↔ hid z j = hid z' j) := by
    intro z z' hz hz'
    obtain ⟨a, ha, hga⟩ := hs z hz
    obtain ⟨a', ha', hga'⟩ := hs z' hz'
    rw [← hga, ← hga']
    constructor
    · intro hf
      have hinj := (plusTDatum X R ex).globalSlot_injective hf
      have hval : ((plusTDatum X R ex).readerSlot x a).val = ((plusTDatum X R ex).readerSlot x a').val := by
        rw [eq_of_heq (Sigma.mk.inj_iff.mp hinj).2]
      have haa : a.val = a'.val := hval
      exact Fin.ext (by rw [ha, ha', haa])
    · intro he
      have haa : a = a' := Fin.ext (by rw [← ha, ← ha', he])
      rw [haa]
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have hP := plusInv_preserved (le_refl _) (plusX X R ex) ws hE hmal hop words
  refine (key (hP _ _ _ ha hb hc) (hP _ _ _ ha' hb' hc')).mp ?_
  have m₁ := plusInv_ML3 (le_refl _) (plusX X R ex) ws hE hmal hop words W s dflt ha hb hc
  have m₂ := plusInv_ML3 (le_refl _) (plusX X R ex) ws hE hmal hop words W s dflt ha' hb' hc'
  change (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt
      (TwistLayout.combineAt op a b c) =
    (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt (TwistLayout.combineAt op a' b' c')
  rw [m₁, m₂, (key ha ha').mpr e₁, (key hb hb').mpr e₂, (key hc hc').mpr e₃]

/-- **The code of the names of the runs at a list of readers**, among `r'` labels. -/
def plusHidLab {r' : ℕ} (hid : 𝒵 → ℕ → Fin 𝐝) (js : List ℕ) (hr : 𝐝 ^ js.length ≤ r') (z : 𝒵) : Fin r' :=
  finTupleCode hr fun i => hid z (js.get i)

/-- **The code of the names of the runs at readers off the variables of the text is a label congruence of `φ` on
`Inv`** (Lemma 14.36, by (ML3)). -/
theorem plusHidLab_congruent (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (hid : 𝒵 → ℕ → Fin 𝐝) (hh : PlusHiddenNamed ws hE words dflt hid) {r' : ℕ} (js : List ℕ)
    (hr : 𝐝 ^ js.length ≤ r') (hjs : ∀ j ∈ js, PlusHidReader E ps j) :
    LabelCongruence op (plusInv (le_refl _) (plusX X R ex) ws hE words) (plusHidLab hid js hr) :=
  labelCongruence_finTupleCode hr (fun i z => hid z (js.get i))
    fun i => plusHid_congruent hmal hop hid hh (hjs _ (List.get_mem js i))

/-- Equal codes of names give equal names at every listed reader. -/
theorem plusHidLab_eq_iff {r' : ℕ} (hid : 𝒵 → ℕ → Fin 𝐝) (js : List ℕ) (hr : 𝐝 ^ js.length ≤ r') (z z' : 𝒵) :
    plusHidLab hid js hr z = plusHidLab hid js hr z' ↔ ∀ j ∈ js, hid z j = hid z' j := by
  unfold plusHidLab
  rw [(finTupleCode_injective hr).eq_iff]
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
    exact congrFun h i
  · exact fun h => funext fun i => h _ (List.get_mem js i)

set_option maxHeartbeats 4000000 in
/-- **A disc of the root without variables of the text has the same labels at two tuples with the same code of the
names at its readers** (Lemmas 14.47, 14.55): when the listed readers contain every reader among its coordinates. -/
theorem plusSubLab_eq_of_hidLab (hid : 𝒵 → ℕ → Fin 𝐝)
    {u' v' : List (Fin (plusRD X R ex).letters)} {e' : Expr (plusRD X R ex).signature u' v'}
    {lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'} {p : List Step}
    {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E (plusRootLab ws hE hid) p W o r')
    (hnv : ∀ i < Expr.arity e', ∀ j : Fin ps.length, ps.get j ≠ i + o) {r'' : ℕ} (js : List ℕ)
    (hr : 𝐝 ^ js.length ≤ r'')
    (hjs : ∀ i < Expr.arity e', (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + o) = .reader x) → i + o ∈ js) {z z' : 𝒵}
    (he : plusHidLab hid js hr z = plusHidLab hid js hr z') :
    lab' z = lab' z' :=
  plusSubLab_eq_of_names hid hD hnv fun i hi hrd => (plusHidLab_eq_iff hid js hr z z').mp he _ (hjs i hi hrd)

end Generic

section Wraps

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) →
    Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []} {ps : List ℕ}
  {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 4000000 in
/-- **The labels of the gate of a wrap by one letter at two tuples with the same names at the readers of its arms**
(Lemma 14.51, the names of Rule 2): let the labels `M z` of the wrap have at its two arms functions of the labels of
two discs of the root without variables of the text; two tuples with the same code of the names at the readers of
both discs give the gate the same labels. -/
theorem plusWrap1_gate_of_names (hid : 𝒵 → ℕ → Fin 𝐝) (x : Letter) {vd : List (Fin (𝐔).letters)}
    (ed : OExpr (𝐔).signature [] vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (M : 𝒵 → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
      (plusWrap1EM X (routeTyping X) (concExtra X) x ed))
    {u₁ v₁ u₂ v₂ : List (Fin (𝐔).letters)} {e₁ : Expr (𝐔).signature u₁ v₁} {e₂ : Expr (𝐔).signature u₂ v₂}
    {lab₁ : 𝒵 → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₁}
    {lab₂ : 𝒵 → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₂}
    {p₁ p₂ : List Step} {W₁ W₂ : List (Fin (𝐔).letters)} {o₁ o₂ : ℕ} {r₁ r₂ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD₁ : DiscAt (𝐓𝐋𝐔).σ e₁ lab₁ 1 E (plusRootLab ws hE hid) p₁ W₁ o₁ r₁)
    (hD₂ : DiscAt (𝐓𝐋𝐔).σ e₂ lab₂ 1 E (plusRootLab ws hE hid) p₂ W₂ o₂ r₂)
    (F₁ : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₁ →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) (plusWrap1G₁ X (routeTyping X) (concExtra X) x))
    (F₂ : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₂ →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) (plusWrap1G₂ X (routeTyping X) (concExtra X) x))
    (hM₁ : ∀ z, (M z).2.1 = F₁ (lab₁ z)) (hM₂ : ∀ z, (M z).2.2.2.1 = F₂ (lab₂ z))
    (hnv₁ : ∀ i < Expr.arity e₁, ∀ j : Fin ps.length, ps.get j ≠ i + o₁)
    (hnv₂ : ∀ i < Expr.arity e₂, ∀ j : Fin ps.length, ps.get j ≠ i + o₂) {r'' : ℕ} (js : List ℕ)
    (hr : 𝐝 ^ js.length ≤ r'')
    (hjs₁ : ∀ i < Expr.arity e₁, (∃ y, (𝐓𝐋𝐔).kindAt 1 E (i + o₁) = .reader y) → i + o₁ ∈ js)
    (hjs₂ : ∀ i < Expr.arity e₂, (∃ y, (𝐓𝐋𝐔).kindAt 1 E (i + o₂) = .reader y) → i + o₂ ∈ js) {z z' : 𝒵}
    (he : plusHidLab hid js hr z = plusHidLab hid js hr z') :
    assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ (M z) =
      assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ (M z') := by
  refine plusWrap1_gate_eq X x ed ρ (M z) (M z') ?_ ?_
  · rw [hM₁, hM₁, plusSubLab_eq_of_hidLab hid hD₁ hnv₁ js hr hjs₁ he]
  · rw [hM₂, hM₂, plusSubLab_eq_of_hidLab hid hD₂ hnv₂ js hr hjs₂ he]

set_option maxHeartbeats 4000000 in
/-- **The labels of the gate of a crossing wrap by one letter at two tuples with the same names at the readers of its
arms** (Lemma 14.51, the names of Rule 2): as `plusWrap1_gate_of_names`, for the gate `plusWrapPG₁ ; plusWrapPG₂`. -/
theorem plusWrapP_gate_of_names (hid : 𝒵 → ℕ → Fin 𝐝) {wP wP' : List (Fin (𝐔).letters)} (x : Letter)
    {up vd : List (Fin (𝐔).letters)} (eP : OExpr (𝐔).signature wP wP')
    (rc : OExpr (𝐔).signature [] [plusLo X (routeTyping X) (concExtra X) x,
      plusLo X (routeTyping X) (concExtra X) (dualLetter x)])
    (chiE : OExpr (𝐔).signature (wP' ++ [plusLo X (routeTyping X) (concExtra X) x])
      ([plusLo X (routeTyping X) (concExtra X) x] ++ up)) (ed : OExpr (𝐔).signature up vd)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (M : 𝒵 → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
      (plusWrapPEM X (routeTyping X) (concExtra X) x eP rc chiE ed))
    {u₁ v₁ u₂ v₂ : List (Fin (𝐔).letters)} {e₁ : Expr (𝐔).signature u₁ v₁} {e₂ : Expr (𝐔).signature u₂ v₂}
    {lab₁ : 𝒵 → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₁}
    {lab₂ : 𝒵 → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₂}
    {p₁ p₂ : List Step} {W₁ W₂ : List (Fin (𝐔).letters)} {o₁ o₂ : ℕ} {r₁ r₂ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD₁ : DiscAt (𝐓𝐋𝐔).σ e₁ lab₁ 1 E (plusRootLab ws hE hid) p₁ W₁ o₁ r₁)
    (hD₂ : DiscAt (𝐓𝐋𝐔).σ e₂ lab₂ 1 E (plusRootLab ws hE hid) p₂ W₂ o₂ r₂)
    (F₁ : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₁ →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
        (plusWrapPG₁ X (routeTyping X) (concExtra X) x eP rc))
    (F₂ : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) e₂ →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
        (plusWrapPG₂ X (routeTyping X) (concExtra X) x chiE))
    (hM₁ : ∀ z, (M z).2.1 = F₁ (lab₁ z)) (hM₂ : ∀ z, (M z).2.2.2.1 = F₂ (lab₂ z))
    (hnv₁ : ∀ i < Expr.arity e₁, ∀ j : Fin ps.length, ps.get j ≠ i + o₁)
    (hnv₂ : ∀ i < Expr.arity e₂, ∀ j : Fin ps.length, ps.get j ≠ i + o₂) {r'' : ℕ} (js : List ℕ)
    (hr : 𝐝 ^ js.length ≤ r'')
    (hjs₁ : ∀ i < Expr.arity e₁, (∃ y, (𝐓𝐋𝐔).kindAt 1 E (i + o₁) = .reader y) → i + o₁ ∈ js)
    (hjs₂ : ∀ i < Expr.arity e₂, (∃ y, (𝐓𝐋𝐔).kindAt 1 E (i + o₂) = .reader y) → i + o₂ ∈ js) {z z' : 𝒵}
    (he : plusHidLab hid js hr z = plusHidLab hid js hr z') :
    assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ (M z) =
      assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ (M z') := by
  refine plusWrapP_gate_eq X x eP rc chiE ed ρ (M z) (M z') ?_ ?_
  · rw [hM₁, hM₁, plusSubLab_eq_of_hidLab hid hD₁ hnv₁ js hr hjs₁ he]
  · rw [hM₂, hM₂, plusSubLab_eq_of_hidLab hid hD₂ hnv₂ js hr hjs₂ he]

end Wraps

end SymPlGH.Paper.Section14Record
