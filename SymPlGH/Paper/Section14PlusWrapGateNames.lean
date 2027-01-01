module

public import SymPlGH.Paper.Section14PlusGateLabels
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Cross

/-!
# The labels of the gate of a wrap read off the names of the runs at its readers (Lemma 14.51, the names of Rule 2;
proof of Lemma 14.36)

The labels of a disc standing in the closed expression are the completion of the prescriptions of the root at its
coordinates (`DiscAt.fillL`). So two tuples at which the root prescribes the same at the coordinates of a disc give
the disc the same labels (`plusSubLab_eq_of_pres`). Off the variables of the text the root prescribes at a reader the
name of its run and nothing elsewhere; so a disc without variables of the text gets the same labels at two tuples
naming the runs at its readers alike (`plusRootPres_eq_of_names`, `plusSubLab_eq_of_names`). The gate `G₁ ; G₂` of
a wrap has its labels read off those of its two arms (`assocGateLabels_congr`): equal labels of the arms give equal
labels of the gate, the datum of the map `Ω` of the wrap besides the list of the wrapped disc (`plusWrap1_gate_eq`,
`plusWrapP_gate_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Assoc

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (readers : Fin n → ℕ) (act : H → R.Perms → R.Perms)

/-- **The labels of the gate are read off the labels of its two arms**: labels of `G₁ ; (G₂ ; W)` with the same labels
at `G₁` and at `G₂` give the gate `G₁ ; G₂` the same labels. -/
theorem assocGateLabels_congr (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q) (G₂ : Expr S Q Mw)
    (W : Expr S Mw w) (μ μ' : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W)))
    (h₁ : μ.2.1 = μ'.2.1) (h₂ : μ.2.2.2.1 = μ'.2.2.2.1) :
    assocGateLabels T readers act ρ G₁ G₂ W μ = assocGateLabels T readers act ρ G₁ G₂ W μ' := by
  unfold assocGateLabels
  rw [h₁, h₂]

end Assoc

end SymPlGH.Paper.StepsDiscs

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 4000000 in
/-- **The labels of a disc of the root at two tuples agree where the root prescribes alike at its coordinates**: the
labels of the disc are the completion of the prescriptions of the root at its coordinates. -/
theorem plusSubLab_eq_of_pres (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {u' v' : List (Fin (plusRD X R ex).letters)} {e' : Expr (plusRD X R ex).signature u' v'}
    {lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'} {p : List Step}
    {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E (plusRootLab ws hE hid) p W o r') {z z' : 𝒵}
    (hpres : ∀ i < Expr.arity e', plusRootPres ws hE hid z (i + o) = plusRootPres ws hE hid z' (i + o)) :
    lab' z = lab' z' := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  subst hl
  exact fillL_congr (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex)) (plusRD_readerCount_pos X R ex) (plusAct X R ex)
    _ _ r' e' hpres

/-- **Off the variables of the text the root prescribes alike at two tuples naming the run alike**: at a coordinate
that is no variable of the text, the prescription is the name of the run at a reader and nothing elsewhere. -/
theorem plusRootPres_eq_of_names (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) {z z' : 𝒵} {i : ℕ}
    (hnv : ∀ j : Fin ps.length, ps.get j ≠ i)
    (hnm : (∃ x, (𝐓𝐋𝐔).kindAt 1 E i = .reader x) → hid z i = hid z' i) :
    plusRootPres ws hE hid z i = plusRootPres ws hE hid z' i := by
  have hsel : ¬ ∃ j : Fin ps.length, ps.get j = i := fun ⟨j, hj⟩ => hnv j hj
  unfold plusRootPres
  rw [dite_eq_right_of_eq_false (eq_false hsel), dite_eq_right_of_eq_false (eq_false hsel)]
  by_cases hrd : ∃ x, (𝐓𝐋𝐔).kindAt 1 E i = .reader x
  · simp only [hrd, ↓reduceIte, hnm hrd]
  · simp only [hrd, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- **A disc of the root without variables of the text has the same labels at two tuples naming the runs at its
readers alike** (Lemmas 14.47, 14.55). -/
theorem plusSubLab_eq_of_names (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {u' v' : List (Fin (plusRD X R ex).letters)} {e' : Expr (plusRD X R ex).signature u' v'}
    {lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'} {p : List Step}
    {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E (plusRootLab ws hE hid) p W o r') {z z' : 𝒵}
    (hnv : ∀ i < Expr.arity e', ∀ j : Fin ps.length, ps.get j ≠ i + o)
    (hnm : ∀ i < Expr.arity e', (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + o) = .reader x) → hid z (i + o) = hid z' (i + o)) :
    lab' z = lab' z' :=
  plusSubLab_eq_of_pres hid hD fun i hi => plusRootPres_eq_of_names hid (hnv i hi) (hnm i hi)

end Generic

section Wraps

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)

/-- **The labels of the gate of a wrap by one letter are read off the labels of its two arms** (Lemma 14.51). -/
theorem plusWrap1_gate_eq (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ μ' : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
      (plusWrap1EM X (routeTyping X) (concExtra X) x ed))
    (h₁ : μ.2.1 = μ'.2.1) (h₂ : μ.2.2.2.1 = μ'.2.2.2.1) :
    assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ μ =
      assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ μ' :=
  assocGateLabels_congr _ _ _ ρ _ _ _ μ μ' h₁ h₂

/-- **The labels of the gate of a crossing wrap by one letter are read off the labels of its two arms** (Lemma
14.51). -/
theorem plusWrapP_gate_eq {wP wP' : List (Fin (𝐔).letters)} (x : Letter) {up vd : List (Fin (𝐔).letters)}
    (eP : OExpr (𝐔).signature wP wP')
    (rc : OExpr (𝐔).signature [] [plusLo X (routeTyping X) (concExtra X) x,
      plusLo X (routeTyping X) (concExtra X) (dualLetter x)])
    (chiE : OExpr (𝐔).signature (wP' ++ [plusLo X (routeTyping X) (concExtra X) x])
      ([plusLo X (routeTyping X) (concExtra X) x] ++ up)) (ed : OExpr (𝐔).signature up vd)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ μ' : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
      (plusWrapPEM X (routeTyping X) (concExtra X) x eP rc chiE ed))
    (h₁ : μ.2.1 = μ'.2.1) (h₂ : μ.2.2.2.1 = μ'.2.2.2.1) :
    assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ μ =
      assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) ρ _ _ _ μ' :=
  assocGateLabels_congr _ _ _ ρ _ _ _ μ μ' h₁ h₂

end Wraps

end SymPlGH.Paper.Section14Record
