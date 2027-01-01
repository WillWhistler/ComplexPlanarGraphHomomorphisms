module

public import SymPlGH.Hardness.Ordinary.CableAtomsBasic
public import SymPlGH.Hardness.Ordinary.CableFieldPair
public import SymPlGH.Hardness.Ordinary.MomentModulus

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cabled unary of a cable

Lemma 37.2.

The drawing (`unaryGadget`) has the ports `u` (base) and `w` (tag). Its core
is the shift of Lemma 35.11, the four-cycle
`H(c₀, c₁) H̄(c₁, c₂) H(c₂, c₃) H̄(c₃, c₀)`, with the field pair `Φ_n(c₀, c₂)`
as a chord inside it (`unaryCore`); the corners `c₀, c₁, c₂` are joined to
`u` by the codes `F, O, G`, the corner `c₃` to `w` by `O`. Its value is the
linked modulus tensor `modLinked` (`unaryGadget_read`), a constant times
`|d_{i(w)}(b(u))|²` (`modLinked_eq`); on the pairs of the cable it is the
unary `|d_b(x)|²` (`liftedUnary`). Every vertex has tally zero: the cycle
alternates `H`, `H̄` and the chord and the spokes carry charge zero.
-/

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher
open scoped BigOperators

variable {b : ℕ}

/-- **The core of the unary**: the chord `φ` from `c₀` to `c₂`, the cycle
`c₂ –hp– c₃ –hm– c₀ –hp– c₁ –hm– c₂`, with the ports `c₂, c₁, c₀, c₃`. -/
def unaryCore (φ hp hm : Fin b) : Gadget b 4 :=
  adj (rot (adj (bare (adj (rot (adj (bare (rot (edge φ))) ⟨0, by omega⟩ hp)) ⟨0, by omega⟩ hm))
    ⟨0, by omega⟩ hp)) ⟨0, by omega⟩ hm

/-- Four spokes, port by port. -/
def spokes4 (s : Fin 4 → Fin b) (g : Gadget b 4) : Gadget b 4 :=
  spokeStep (s 3) (spokeStep (s 2) (spokeStep (s 1) (spokeStep (s 0) g)))

/-- The first port merged into the second by an identity edge. -/
def merge01 {n : ℕ} (one : Fin b) (g : Gadget b (n + 2)) : Gadget b (n + 1) :=
  sum0 (adj g ⟨0, by omega⟩ one)

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- The value of the unary core gadget at `x` is `M φ (x 2) (x 0) · M hp (x 3) (x 0) · M hm (x 2)
    (x 3) · M hp (x 1) (x 2) · M hm (x 0) (x 1)`. -/
theorem unaryCore_value (φ hp hm : Fin b) (x : Fin 4 → C) :
    (unaryCore φ hp hm).value M x =
      M φ (x 2) (x 0) * M hp (x 3) (x 0) * M hm (x 2) (x 3) * M hp (x 1) (x 2) * M hm (x 0) (x 1) := by
  unfold unaryCore
  simp only [rot_value, adj_value, bare_value, edge_value]
  simp only [Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd,
    Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

/-- Adding a spoke of label `k` sums the gadget over the new port against `M_k`. -/
theorem spokeStep_value (k : Fin b) (g : Gadget b 4) (y : Fin 4 → C) :
    (spokeStep k g).value M y = ∑ c : C, g.value M ![c, y 0, y 1, y 2] * M k (y 3) c := by
  rw [sum0_value]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rot_value, rot_value, rot_value, rot_value, adj_value, bare_value]
  have e : ∀ i : Fin 5, ((((Fin.cons c y : Fin 5 → C) ∘ finRotate 5) ∘ finRotate 5) ∘ finRotate 5 ∘ finRotate 5) i =
      ![y 3, c, y 0, y 1, y 2] i := by
    intro i; fin_cases i <;> rfl
  have e' : (((((Fin.cons c y : Fin 5 → C) ∘ finRotate 5) ∘ finRotate 5) ∘ finRotate 5) ∘ finRotate 5) =
      ![y 3, c, y 0, y 1, y 2] := funext e
  rw [e']
  have e2 : (![y 3, c, y 0, y 1, y 2] ∘ Fin.succ) = ![c, y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  rw [e2]
  rfl

/-- Adding four spokes sums the gadget over four new ports against the spoke labels. -/
theorem spokes4_value (s : Fin 4 → Fin b) (g : Gadget b 4) (x : Fin 4 → C) :
    (spokes4 s g).value M x =
      ∑ c₃ : C, (∑ c₂ : C, (∑ c₁ : C, (∑ c₀ : C, g.value M ![c₀, c₁, c₂, c₃] * M (s 0) (x 0) c₀) *
        M (s 1) (x 1) c₁) * M (s 2) (x 2) c₂) * M (s 3) (x 3) c₃ := by
  dsimp only [spokes4]
  rw [spokeStep_value]
  refine Finset.sum_congr rfl fun c₃ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [spokeStep_value]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  congr 1
  rw [spokeStep_value]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  congr 1
  rw [spokeStep_value]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

/-- With the identity label, merging the first two ports evaluates the gadget at a repeated colour. -/
theorem merge01_value [DecidableEq C] {n : ℕ} (one : Fin b) (hone : ∀ u v, M one u v = if u = v then 1 else 0)
    (g : Gadget b (n + 2)) (x : Fin (n + 1) → C) :
    (merge01 one g).value M x = g.value M (Fin.cons (x 0) x) := by
  unfold merge01
  rw [sum0_value]
  simp only [adj_value, hone, pathSource, pathTarget]
  rw [Finset.sum_eq_single (x 0)]
  · simp
  · intro r _ hr; simp [hr]
  · simp

/-- With the identity label, merging twice evaluates the gadget at `[u, u, u, w]`. -/
theorem merge2_value {C' K' : Type} [Fintype C'] [Field K'] [DecidableEq C'] {b : ℕ} (M : Fin b → Matrix C' C' K')
    (one : Fin b) (hone : ∀ u v, M one u v = if u = v then 1 else 0) (g : Gadget b 4) (u w : C') :
    (merge01 one (merge01 one g)).value M ![u, w] = g.value M ![u, u, u, w] := by
  rw [merge01_value _ _ hone, merge01_value _ _ hone]
  exact congrArg _ (by funext i; fin_cases i <;> rfl)

section Structure

variable {b : ℕ}

/-- Adding a spoke to a linked gadget keeps it linked. -/
theorem spokeStep_linked (k : Fin b) (g : Gadget b 4) (h : Linked g) : Linked (spokeStep k g) :=
  sum0_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (bare_adj_linked g k h)))))

/-- Adding four spokes to a linked gadget keeps it linked. -/
theorem spokes4_linked (s : Fin 4 → Fin b) (g : Gadget b 4) (h : Linked g) : Linked (spokes4 s g) :=
  spokeStep_linked _ _ (spokeStep_linked _ _ (spokeStep_linked _ _ (spokeStep_linked _ _ h)))

/-- Merging two ports of a linked gadget keeps it linked. -/
theorem merge01_linked {n : ℕ} (one : Fin b) (g : Gadget b (n + 2)) (h : Linked g) : Linked (merge01 one g) :=
  sum0_linked _ (adj_linked _ _ _ h)

/-- The unary core gadget is linked. -/
theorem unaryCore_linked (φ hp hm : Fin b) : Linked (unaryCore φ hp hm) := by
  unfold unaryCore
  have h1 := rot_linked _ (edge_linked φ)
  have h2 := rot_linked _ (bare_adj_linked _ hp h1)
  have h3 := adj_linked _ ⟨0, by omega⟩ hm h2
  have h4 := rot_linked _ (bare_adj_linked _ hp h3)
  exact adj_linked _ ⟨0, by omega⟩ hm h4

variable (charge : Fin b → ℤ)

/-- Adding four charge-zero spokes keeps zero tally. -/
theorem spokes4_tallied (s : Fin 4 → Fin b) (g : Gadget b 4) (h : Tallied g charge fun _ => 0)
    (hs : ∀ j, charge (s j) = 0) : Tallied (spokes4 s g) charge fun _ => 0 := by
  unfold spokes4
  have g1 := spokeStep_tallied charge (s 0) _ h (by simp [hs])
  have g2 := spokeStep_tallied charge (s 1) _ g1 (by simp [hs])
  have g3 := spokeStep_tallied charge (s 2) _ g2 (by simp [hs])
  have g4 := spokeStep_tallied charge (s 3) _ g3 (by simp [hs])
  refine g4.congr charge ?_
  funext p; fin_cases p <;> simp [hs]

/-- Merging with a charge-zero identity keeps zero tally. -/
theorem merge01_tallied {n : ℕ} (one : Fin b) (hone : charge one = 0) (g : Gadget b (n + 2))
    (h : Tallied g charge fun _ => 0) : Tallied (merge01 one g) charge fun _ => 0 := by
  unfold merge01
  have a := adj_tallied charge g ⟨0, by omega⟩ one h
  refine (sum0_tallied charge _ (a.congr charge (t' := fun _ => 0) ?_) rfl).congr charge rfl
  funext p
  simp [hone]

/-- With charges `0, 1, -1`, the unary core gadget has zero tally. -/
theorem unaryCore_tallied (φ hp hm : Fin b) (hφ : charge φ = 0) (h1 : charge hp = 1) (h2 : charge hm = -1) :
    Tallied (unaryCore φ hp hm) charge fun _ => 0 := by
  unfold unaryCore
  have e1 := rot_tallied' charge _ (edge_tallied charge φ) (t' := fun _ => 0)
    (by intro j; simp [hφ])
  have b2 := (bare_tallied charge _ e1).congr charge (t' := ![0, 0, 0]) (by funext p; fin_cases p <;> rfl)
  have e2 := (adj_tallied charge _ ⟨0, by omega⟩ hp b2).congr charge
    (t' := ![1, 1, 0]) (by funext p; fin_cases p <;> simp [h1, pathSource, pathTarget])
  have e3 := rot_tallied' charge _ e2 (t' := ![0, 1, 1]) (by intro j; fin_cases j <;> rfl)
  have e4 := (adj_tallied charge _ ⟨0, by omega⟩ hm e3).congr charge
    (t' := ![-1, 0, 1]) (by funext p; fin_cases p <;> simp [h2, pathSource, pathTarget])
  have b5 := (bare_tallied charge _ e4).congr charge (t' := ![0, -1, 0, 1]) (by funext p; fin_cases p <;> rfl)
  have e5 := (adj_tallied charge _ ⟨0, by omega⟩ hp b5).congr charge
    (t' := ![1, 0, 0, 1]) (by funext p; fin_cases p <;> simp [h1, pathSource, pathTarget])
  have e6 := rot_tallied' charge _ e5 (t' := ![1, 1, 0, 0]) (by intro j; fin_cases j <;> rfl)
  refine (adj_tallied charge _ ⟨0, by omega⟩ hm e6).congr charge ?_
  funext p; fin_cases p <;> simp [h2, pathSource, pathTarget]

end Structure

end SymPlGH.Drawn

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.Drawn SymPlGH.Cable
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- The F-code binary is the indicator of the same F-class. -/
theorem codeF_eq (u v : Fin L.order) : codeF C ![u, v] = if SameF C u v then 1 else 0 := by
  unfold codeF sameF
  split_ifs <;> simp_all

/-- The G-code binary is the indicator of the same G-class. -/
theorem codeG_eq (u v : Fin L.order) : codeG C ![u, v] = if SameG C u v then 1 else 0 := by
  unfold codeG sameG
  split_ifs <;> simp_all

/-- The O-code signature on two colours is the indicator of the same O-class. -/
theorem codeO_eq (u v : Fin L.order) : codeO C ![u, v] = if SameO C u v then 1 else 0 := by
  unfold codeO
  split_ifs <;> simp_all

/-- The constant of the cabled unary: `w · N h`. -/
def unaryConst : ℂ := (fibreSize C : ℂ) * (crossConst C * C.h)

/-- The labels of the cabled unary of the moment `n`. -/
structure UnaryIndex (C : SeparatedChart P L X) (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) (n : ℕ)
    extends CodeIndex C R where
  iG : Fin m
  iPhi : Fin m
  readG : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iG u v) = if SameG C u v then 1 else 0
  readPhi : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iPhi u v) = (unaryConst C)⁻¹ * phiClass P L n u v

/-- **The drawing of the cabled unary.** -/
def unaryGadget (Lb : ChartLabels L R) {n : ℕ} (ui : UnaryIndex C R n) : Gadget Lb.nb 2 :=
  merge01 Lb.one (merge01 Lb.one (spokes4 ![Lb.lab ui.iG, Lb.lab ui.iO, Lb.lab ui.iF, Lb.lab ui.iO]
    (unaryCore (Lb.lab ui.iPhi) Lb.hp Lb.hm)))

/-- A triple sum may be taken in reverse order. -/
theorem sum3_rev {α : Type} [Fintype α] (F : α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ b, ∑ a, F a b c := by
  calc (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The reading of the cabled unary**: `(w N h)⁻¹` times the linked modulus tensor. -/
theorem unaryGadget_read (Lb : ChartLabels L R) {n : ℕ} (ui : UnaryIndex C R n) (u w : Fin L.order) :
    Lb.F.complexEmbedding ((unaryGadget C Lb ui).value Lb.M ![u, w]) = (unaryConst C)⁻¹ * modLinked C n u w := by
  unfold unaryGadget
  rw [merge2_value _ _ Lb.oneRead, spokes4_value Lb.M]
  simp only [unaryCore_value, map_sum, map_mul, Lb.labRead, Lb.hpRead, Lb.hmRead, ui.readG, ui.readPhi,
    ui.readF, ui.readO, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  unfold modLinked
  simp only [codeF_eq, codeG_eq, codeO_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₃ _ => ?_
  rw [sum3_rev]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  simp only [modClass, phiClass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.star_def]
  rw [core_symm' c₀ c₃, core_symm' c₂ c₁, core_symm' c₂ c₀, core_symm' c₂ c₃, core_symm' c₀ c₁]
  split_ifs <;> ring

/-- The modulus reader is the reader. -/
theorem modulusReader_eq (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e) :
    modulusReader C n i p k x = reader C n i p k x := rfl

/-- The strand pins of one cable colour are its two wires. -/
theorem pins_one (x : Fin 1 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    strandPins (cableColour L) false x = ![cableColour L (x 0) 0, cableColour L (x 0) 1] := by
  funext t; fin_cases t <;> rfl

/-- The cabled unary gadget is linked. -/
theorem unaryGadget_linked (Lb : ChartLabels L R) {n : ℕ} (ui : UnaryIndex C R n) :
    Linked (unaryGadget C Lb ui) := by
  unfold unaryGadget
  exact merge01_linked _ _ (merge01_linked _ _ (spokes4_linked _ _ (unaryCore_linked _ _ _)))

/-- The cabled unary gadget has zero tally. -/
theorem unaryGadget_tallied (Lb : ChartLabels L R) {n : ℕ} (ui : UnaryIndex C R n) :
    Tallied (unaryGadget C Lb ui) Lb.charge fun _ => 0 := by
  unfold unaryGadget
  refine merge01_tallied _ _ Lb.oneCharge _ (merge01_tallied _ _ Lb.oneCharge _
    (spokes4_tallied _ _ _ (unaryCore_tallied _ _ _ _ (Lb.labCharge _) Lb.hpCharge Lb.hmCharge) ?_))
  intro j; fin_cases j <;> simp [Lb.labCharge]

/-- **The cabled unary of a cable** (Lemma 37.3). -/
def liftedUnary (Lb : ChartLabels L R) {n : ℕ} (ui : UnaryIndex C R n) (b : Cable C) :
    LiftedAtom (cableSetting C Lb ui.toCodeIndex b) 1 (unaryTensor C n b) where
  table := gadgetTable C Lb ui.toCodeIndex b false (n := 1) (unaryGadget C Lb ui)
  draw := gadgetDrawing C Lb ui.toCodeIndex b false (n := 1) (unaryGadget C Lb ui)
  conn := gadgetDrawing_conn C Lb ui.toCodeIndex b false (n := 1) _
    (drawingConn_of_linked _ (unaryGadget_linked C Lb ui))
  bal := gadgetDrawing_balanced C Lb ui.toCodeIndex b false (n := 1) _ (unaryGadget_tallied C Lb ui)
  local₀ x h := by
    obtain ⟨p, p', hp⟩ := h
    exact absurd (by rw [Subsingleton.elim p p']) hp
  local₁ x h := by
    obtain ⟨p, p', hp⟩ := h
    exact absurd (by rw [Subsingleton.elim p p']) hp
  restrict y := by
    show Lb.F.complexEmbedding ((unaryGadget C Lb ui).value Lb.M
      (strandPins (cableColour L) false fun j => ((cableSetting C Lb ui.toCodeIndex b).emb (y j)).val)) = _
    erw [pins_one, unaryGadget_read, modLinked_eq, colour_emb']
    simp only [unaryTensor, modulusBinary, blockPairColour, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, label_colour, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, cab,
      modulusReader_eq, κ_eq, pow_one]
    unfold unaryConst
    have hw : (fibreSize C : ℂ) ≠ 0 := by
      have h1 := C.two_le_h; have h2 := C.s_pos
      exact_mod_cast (show fibreSize C ≠ 0 from
        Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by positivity)) (by omega)))
    have hN : crossConst C * C.h ≠ 0 := by
      have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
      have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
      unfold crossConst
      exact mul_ne_zero (mul_ne_zero this (mul_ne_zero (mul_ne_zero (h_ne_zero C) hs)
        (pow_ne_zero _ two_ne_zero))) (h_ne_zero C)
    unfold crossConst at hN ⊢
    field_simp
    rw [show ((cableSetting C Lb ui.toCodeIndex b).w : ℂ) = fibreSize C from rfl]
    have hL : (L.order : ℂ) * C.h * C.s ≠ 0 := by
      have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
      have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
      exact mul_ne_zero (mul_ne_zero this (h_ne_zero C)) hs
    rw [mul_div_cancel_left₀ _ hL, mul_div_cancel_left₀ _ hw]

end SymPlGH.Hardness.Ordinary.Moments
