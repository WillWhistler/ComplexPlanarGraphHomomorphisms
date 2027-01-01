module

public import SymPlGH.Paper.Section14RecordKitCatalogueCovers
public import SymPlGH.Paper.Section14RecordProgramOpsM2Size
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWLPEmission

/-!
# The numbers of the operations on forms at the matrix of the datum (proof of Lemma 14.23)

At the matrix of the datum the operations of the kit on base-vector forms (`concreteFormOps`) write wires and scalars
of rotations at most `routeRotBound`, the scalars of the gathering maps and the label of the number `1` below a
constant, and the label of a gathering map of wires at most `Z` below a bound in `Z` (`concreteFormOps_nums`); the
label of the base vector of a wire `a` is at most `a`, the constant of (B2) of a wire `m` is `4 m` and its decoder at
most `m + 1`. The letters and the bank wire types of the kit are at most one bound (`route_letters_banks_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- The operations on forms, read across an equality of the banks, keep their numbers. -/
theorem KitFormOps.nums_cast {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) :
    (e ▸ ops).baseTag = ops.baseTag ∧ (e ▸ ops).rotWire = ops.rotWire ∧ (e ▸ ops).rotConst = ops.rotConst ∧
      (e ▸ ops).gatherTag = ops.gatherTag ∧ (e ▸ ops).gatherConst = ops.gatherConst ∧
      (e ▸ ops).unitTag = ops.unitTag := by
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- The bound of the wires, scalars and labels of the operations on forms that do not depend on wires. -/
def routeOpsBound : ℕ := routeRotBound X + (8 * (gatherScales X).length + 11) + unitTag X

/-- The bound of the labels of the gathering maps of wires at most `Z`. -/
def routeGatherBound (Z : ℕ) : ℕ := entBase X + 8 * ((Z + 2) ^ 2 + 1) ^ 2 + 3

theorem gatherOptCode_vacOpt_le {Z : ℕ} {o : Option ℕ} (h : ∀ w ∈ o, w ≤ Z) :
    gatherOptCode (vacOpt X o) ≤ Z + 1 := by
  rcases o with _ | w
  · simp [gatherOptCode, vacOpt]
  · have := h w rfl
    simp only [gatherOptCode, vacOpt, Option.map_some]
    show (routeBanks X).vacOf w + 1 ≤ Z + 1
    show w / 4 / 2 + 1 ≤ Z + 1
    have : w / 4 / 2 ≤ w := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    omega

theorem pair_le_sq {a b Z : ℕ} (ha : a ≤ Z) (hb : b ≤ Z) : Nat.pair a b ≤ (Z + 1) ^ 2 := by
  have h := Nat.pair_lt_max_add_one_sq a b
  have : max a b + 1 ≤ Z + 1 := by omega
  have : (max a b + 1) ^ 2 ≤ (Z + 1) ^ 2 := Nat.pow_le_pow_left this 2
  omega

open scoped Classical in
/-- **The numbers of the operations on forms at the matrix of the datum.** -/
theorem concreteFormOps_nums :
    (∀ s Q b, (concreteFormOps X r).rotWire s Q b ≤ routeOpsBound X) ∧
      (∀ s Q b, (concreteFormOps X r).rotWire s Q b ≤ routeRotBound X) ∧
      (∀ R L Q, (concreteFormOps X r).rotConst R L Q ≤ routeOpsBound X) ∧
      (∀ R₁ L₁ R₂ L₂, (concreteFormOps X r).gatherConst R₁ L₁ R₂ L₂ ≤ routeOpsBound X) ∧
      (concreteFormOps X r).unitTag ≤ routeOpsBound X ∧
      (∀ a, (concreteFormOps X r).baseTag a ≤ a) ∧
      ∀ Z, ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
        (concreteFormOps X r).gatherTag R₁ L₁ R₂ L₂ ≤ routeGatherBound X Z := by
  have e₁ : (concreteFormOps X r).baseTag = (routeFormOps X r).baseTag := (KitFormOps.nums_cast _ _).1
  have e₂ : (concreteFormOps X r).rotWire = (routeFormOps X r).rotWire := (KitFormOps.nums_cast _ _).2.1
  have e₃ : (concreteFormOps X r).rotConst = (routeFormOps X r).rotConst := (KitFormOps.nums_cast _ _).2.2.1
  have e₄ : (concreteFormOps X r).gatherTag = (routeFormOps X r).gatherTag := (KitFormOps.nums_cast _ _).2.2.2.1
  have e₅ : (concreteFormOps X r).gatherConst = (routeFormOps X r).gatherConst :=
    (KitFormOps.nums_cast _ _).2.2.2.2.1
  have e₆ : (concreteFormOps X r).unitTag = (routeFormOps X r).unitTag := (KitFormOps.nums_cast _ _).2.2.2.2.2
  obtain ⟨hW, hR⟩ := routeRot_le X r
  refine ⟨fun s Q b => ?_, fun s Q b => ?_, fun R L Q => ?_, fun R₁ L₁ R₂ L₂ => ?_, ?_, fun a => ?_, ?_⟩
  · rw [e₂]; exact (hW s Q b).trans (by unfold routeOpsBound; omega)
  · rw [e₂]; exact hW s Q b
  · rw [e₃]; exact (hR R L Q).trans (by unfold routeOpsBound; omega)
  · rw [e₅]
    show gatherIdx X _ ≤ _
    unfold gatherIdx routeOpsBound
    have := List.idxOf_le_length (a := gatherScale X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂))
      (l := gatherScales X)
    omega
  · rw [e₆]; show unitTag X ≤ _; unfold routeOpsBound; omega
  · rw [e₁]; show a / 4 / 2 ≤ a; exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  · intro Z R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄
    rw [e₄]
    show entGatherTag X _ _ _ _ ≤ _
    unfold entGatherTag routeGatherBound
    have a₁ := pair_le_sq (gatherOptCode_vacOpt_le X h₁) (gatherOptCode_vacOpt_le X h₂)
    have a₂ := pair_le_sq (gatherOptCode_vacOpt_le X h₃) (gatherOptCode_vacOpt_le X h₄)
    have a₃ := pair_le_sq (a := Nat.pair (gatherOptCode (vacOpt X R₁)) (gatherOptCode (vacOpt X L₁)))
      (b := Nat.pair (gatherOptCode (vacOpt X R₂)) (gatherOptCode (vacOpt X L₂))) (Z := (Z + 2) ^ 2) (by
        have : (Z + 1 + 1) ^ 2 = (Z + 2) ^ 2 := by ring
        omega) (by
        have : (Z + 1 + 1) ^ 2 = (Z + 2) ^ 2 := by ring
        omega)
    omega

theorem vacScalar_le (m : ℕ) : vacScalar m ≤ 4 * m := le_rfl

theorem routeDecoder_le (s : Bool) (b : ℕ) : routeDecoder s b ≤ b + 1 := by
  unfold routeDecoder
  have : 2 * (b / 4 / 2) ≤ b := by omega
  omega

/-- The bound of the letters and of the bank wire types of the kit. -/
def routeLetterBound : ℕ :=
  ((routeBlocks X).letters ++ (routeBanks X).banks true ++ (routeBanks X).banks false).foldr max 0

theorem route_letters_banks_le :
    (∀ a ∈ (routeBlocks X).letters, a ≤ routeLetterBound X) ∧
      ∀ s N, (recordKit X r).bank s ((recordKit X r).wire N) → N ≤ routeLetterBound X := by
  refine ⟨fun a ha => le_foldr_max_nat (by simp [ha]), fun s N hN => ?_⟩
  have h := recordKit_bank_iff.1 hN
  cases s
  · exact le_foldr_max_nat (by simp [h])
  · exact le_foldr_max_nat (by simp [h])

end Route

end SymPlGH.Paper.Section14Record
