module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2
public import SymPlGH.Paper.Section14PlusDiscFrontVarsReads
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14PlusKeyFrontVars
public import SymPlGH.Paper.Section14PlusWrapGateNames

/-! The two reader coordinates of the cup of a one-letter wrap (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

section Read

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type} [Group G]
  {d : ℕ} {code : G ↪ Fin d} {readers : Fin n → ℕ} {hpos : ∀ a, 0 < readers a} {act : H → G → G}

private theorem wrap_read_filled (pres : ℕ → Option (Fin d)) (ρ : H) {a b : Fin n} {v : List (Fin n)}
    (f : Expr S [] [a,b]) (g : Expr S [a,b] v) (hf : Expr.arity f = 7) :
    let e := Expr.comp (Expr.tensor (Expr.id []) (Expr.comp f (readsOn [a,b]))) g
    let lab := fillL σ code hpos act pres ρ e
    valsAt e lab 13 = (((pres 13).map (decSlot hpos a)).getD ⟨0, hpos a⟩).val ∧
    valsAt e lab 16 = (((pres 16).map (decSlot hpos b)).getD ⟨0, hpos b⟩).val := by
  intro e lab
  have h1 := labShift_comp_left (Expr.tensor (Expr.id []) (Expr.comp f (readsOn [a,b]))) g lab
  have h2 := labShift_tensor_right (Expr.id []) (Expr.comp f (readsOn [a,b])) lab.2.1
  have h3 := labShift_comp_right f (readsOn [a,b]) lab.2.1.2.2
  have h : LabShift e lab 11 (readsOn [a,b]) lab.2.1.2.2.2.2 := by
    have h := (h1.trans h2).trans h3
    rw [hf] at h
    exact h
  have h13 := h.2 2 (by change 2 < 7; decide)
  have h16 := h.2 5 (by change 5 < 7; decide)
  refine ⟨h13.trans ?_, h16.trans ?_⟩
  · change (((pres (1+1+(1+Expr.arity f)+(1+1)+1)).map (decSlot hpos a)).getD ⟨0, hpos a⟩).val = _
    rw [hf]
  · change (((pres (1+1+(1+2)+(1+Expr.arity f)+(1+1)+1)).map (decSlot hpos b)).getD ⟨0, hpos b⟩).val = _
    rw [hf]

end Read

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}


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

local notation "𝐔" => plusRD X R ex
local notation "𝐏" => (plusTDatum X R ex).Perms
local notation "𝐥𝐨" => plusLo X R ex
local notation "𝐰" => plusWrap1E X R ex x ed
local notation "𝐰𝐌" => plusWrap1EM X R ex x ed

set_option maxHeartbeats 2000000 in
/-- The two labels of the read cup, in the signature with mirrors, are the numbers
prescribed at the two reader coordinates of the root. -/
theorem plusWrap1_vals_at (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐰)} {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (𝐰) lab 1 E (plusRootLab ws hE hid) p W o ρ) (z : 𝒵) :
    valsAt (𝐰𝐌) ((𝐔).labelsToMirrors (𝐰) (lab z)) 13 =
      (plusPresNum ws hE hid z (o+13) (𝐥𝐨 x)).val ∧
    valsAt (𝐰𝐌) ((𝐔).labelsToMirrors (𝐰) (lab z)) 16 =
      (plusPresNum ws hE hid z (o+16) (𝐥𝐨 (dualLetter x))).val := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  have hm : labelVals (𝐰𝐌) ((𝐔).labelsToMirrors (𝐰) (lab z)) = labelVals (𝐰) (lab z) :=
    labelVals_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐰) (lab z)
  unfold valsAt
  rw [hm, hl, Nat.add_comm o 13, Nat.add_comm o 16]
  let f := wordCup (𝐥𝐨) (letterCupOf (𝐥𝐨) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x]
  let g := Expr.comp (Expr.tensor (Expr.id (S := (𝐔).signature) [𝐥𝐨 x]) (Expr.id [𝐥𝐨 (dualLetter x)]))
    (Expr.tensor (Expr.id [𝐥𝐨 x]) (Expr.tensor ed (Expr.id [𝐥𝐨 (dualLetter x)])))
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  exact wrap_read_filled (σ := (𝐓𝐋𝐔).σ) (code := textLabelCode (plusTDatum X R ex))
    (hpos := plusRD_readerCount_pos X R ex) (act := plusAct X R ex)
    (fun i => plusRootPres ws hE hid z (i + o)) ρ (a := 𝐥𝐨 x) (b := 𝐥𝐨 (dualLetter x)) f g hf

/-- Read the same coordinates using the offset determined by the path. -/
theorem plusWrap1_vals_offAt (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐰)} {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (𝐰) lab 1 E (plusRootLab ws hE hid) p W o ρ) (z : 𝒵) :
    valsAt (𝐰𝐌) ((𝐔).labelsToMirrors (𝐰) (lab z)) 13 =
      (plusPresNum ws hE hid z (offAt E p + 13) (𝐥𝐨 x)).val ∧
    valsAt (𝐰𝐌) ((𝐔).labelsToMirrors (𝐰) (lab z)) 16 =
      (plusPresNum ws hE hid z (offAt E p + 16) (𝐥𝐨 (dualLetter x))).val := by
  have ho : offAt E p = o := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  rw [ho]
  exact plusWrap1_vals_at hid x ed hD z

private theorem valsAt_same_first {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    {u v w w' : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (g' : Expr S v w')
    (μ : Expr.Labels G readers (Expr.comp f g)) (μ' : Expr.Labels G readers (Expr.comp f g'))
    (h : μ.2.1 = μ'.2.1) (i : ℕ) (hi : i < Expr.arity f) :
    valsAt (Expr.comp f g) μ (i + 1) = valsAt (Expr.comp f g') μ' (i + 1) := by
  rw [(labShift_comp_left f g μ).2 i hi, (labShift_comp_left f g' μ').2 i hi, h]

set_option maxHeartbeats 2000000 in
/-- Replacing the inner expression, as when dropping colour readers, preserves the two
readings whenever the first arm of the gate keeps its labels. -/
theorem plusWrap1_vals_of_gate (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) (𝐰)} {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (𝐰) lab 1 E (plusRootLab ws hE hid) p W o ρ) (z : 𝒵)
    {vd' : List (Fin (𝐔).letters)} (ed' : OExpr (𝐔).signature [] vd')
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1EM X R ex x ed'))
    (hμ : μ.2.1 = ((𝐔).labelsToMirrors (𝐰) (lab z)).2.1) :
    valsAt (plusWrap1EM X R ex x ed') μ 13 =
      (plusPresNum ws hE hid z (offAt E p + 13) (𝐥𝐨 x)).val ∧
    valsAt (plusWrap1EM X R ex x ed') μ 16 =
      (plusPresNum ws hE hid z (offAt E p + 16) (𝐥𝐨 (dualLetter x))).val := by
  let f := wordCup (𝐥𝐨) (letterCupOf (𝐥𝐨) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x]
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  have ha : Expr.arity (plusWrap1G₁ X R ex x) = 17 := by
    change 1 + 1 + Expr.arity ((𝐔).toMirrors (plusRC X R ex x)) = 17
    refine (congrArg (fun k => 1 + 1 + k) (mapSig_arity (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (plusRC X R ex x))).trans ?_
    change 1 + 1 + (1 + Expr.arity f + 7) = 17
    rw [hf]
  let g {v : List (Fin (𝐔).letters)} (d : OExpr (𝐔).signature [] v) :=
    Expr.comp (plusWrap1G₂ X R ex x) (Expr.tensor (Expr.id [𝐥𝐨 x])
      (Expr.tensor ((𝐔).toMirrors d) (Expr.id [𝐥𝐨 (dualLetter x)])))
  have ht := valsAt_same_first (G := 𝐏) (readers := 𝐫𝐝) (plusWrap1G₁ X R ex x) (g ed') (g ed) μ
    ((𝐔).labelsToMirrors (𝐰) (lab z)) hμ
  obtain ⟨h₁, h₂⟩ := plusWrap1_vals_offAt hid x ed hD z
  exact ⟨(ht 12 (lt_of_lt_of_eq (by decide : 12 < 17) ha.symm)).trans h₁, (ht 15 (lt_of_lt_of_eq (by decide : 15 < 17) ha.symm)).trans h₂⟩


end SymPlGH.Paper.Section14Record
