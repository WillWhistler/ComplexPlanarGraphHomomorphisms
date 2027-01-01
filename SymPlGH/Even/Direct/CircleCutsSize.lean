module

public import SymPlGH.Even.Direct.CircleCutsRot
public import SymPlGH.Even.Direct.White.WhitePetalFuseWithin
public import SymPlGH.Even.Direct.FuseConnElim

/-!
# Recipes with short caps

Lemma 14.20 (the transports, the splittings and the normalization of the factors
bend one-letter currents) and Lemma 14.34 (a circle inside a recipe is cut once).

A circle cut is a read cap letter, so a recipe has at most as many circle cuts as its cap words have letters
(`Expr.cutCount_le_capSize`). The pieces the fusion writes beside the maps of its nodes bend only one-letter currents:
the transport of a factor and of the two factors across a word (`capSize_tauOpt`, `capSize_pairTransE`), the
splitting of a joined factor and the normalization of a list of factors (`capSize_vjoinE`, `capSize_vnormE`). So a
rotation adds at most four circle cuts to the map of a node (`cutCount_rotPay_le`, `cutCount_rotKNF_le`), and the
juxtaposition of two nodes at most twelve to their maps (`cutCount_tensorPay_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The letters of the cap words of a recipe.** -/
def capSize (r : SymPlGH.Record.Direct.Expr) : ℕ := ((capAddrs r).map fun w => (ws.word w).length).sum

/-- A coupon has cap size zero. -/
@[simp] theorem capSize_coupon (l s t : ℕ) : capSize ws (.coupon l s t) = 0 := rfl

/-- An identity has cap size zero. -/
@[simp] theorem capSize_identity (w : ℕ) : capSize ws (.identity w) = 0 := rfl

/-- A cup has cap size zero. -/
@[simp] theorem capSize_cup (w : ℕ) : capSize ws (.cup w) = 0 := rfl

/-- The cap size of a cap is the length of its word. -/
@[simp] theorem capSize_cap (w : ℕ) : capSize ws (.cap w) = (ws.word w).length := by simp [capSize, capAddrs]

/-- The cap size of a composite is the sum over its factors. -/
@[simp] theorem capSize_comp (f g : SymPlGH.Record.Direct.Expr) :
    capSize ws (.comp f g) = capSize ws f + capSize ws g := by simp [capSize, capAddrs]

/-- The cap size of a tensor is the sum over its factors. -/
@[simp] theorem capSize_tensor (f g : SymPlGH.Record.Direct.Expr) :
    capSize ws (.tensor f g) = capSize ws f + capSize ws g := by simp [capSize, capAddrs]

/-- Identity expressions have cap size zero. -/
@[simp] theorem capSize_idsE (e₀ : ℕ) : ∀ as : List ℕ, capSize ws (idsE e₀ as) = 0
  | [] => rfl
  | a :: as => by simp [idsE, capSize_idsE e₀ as]

variable {ws} in
/-- **A respelling keeps the letters of the cap words.** -/
theorem capSize_respell {ws' : WordProgram} : ∀ {r r' : SymPlGH.Record.Direct.Expr},
    RespellRel ws ws' r r' → capSize ws' r' = capSize ws r
  | .coupon _ _ _, .coupon _ _ _, _ => rfl
  | .identity _, .identity _, _ => rfl
  | .cup _, .cup _, _ => rfl
  | .cap _, .cap _, h => by rw [capSize_cap, capSize_cap, CopyRel.word h]
  | .comp _ _, .comp _ _, h => by rw [capSize_comp, capSize_comp, capSize_respell h.1, capSize_respell h.2]
  | .tensor _ _, .tensor _ _, h => by rw [capSize_tensor, capSize_tensor, capSize_respell h.1, capSize_respell h.2]

/-- The read cap letters of a recipe are at most the letters of its cap words. -/
theorem length_capLetters_le (r : SymPlGH.Record.Direct.Expr) : (capLetters ws rail r).length ≤ capSize ws r := by
  unfold capLetters capSize
  refine (List.length_filter_le _ _).trans_eq ?_
  rw [List.length_flatMap]
  simp [length_posWord]

/-- **A recipe has at most as many circle cuts as its cap words have letters.** -/
theorem cutCount_le_capSize {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length) :
    cutCount ws listOne tsrc rail r ≤ capSize ws r := by
  have hR := respellRel_respellFrom ws r.addresses.length r 0 hw (by omega)
  unfold cutCount circleCutsOf
  exact ((List.length_filter_le _ _).trans (length_capLetters_le _ rail _)).trans_eq (capSize_respell hR)

end Expr

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {cross : List ℕ}

/-- The optional identity has cap size zero. -/
theorem capSize_idOpt (o : Option ℕ) : Expr.capSize ws (X.idOpt F o) = 0 := by
  cases o <;> rfl

/-- The optional vacuum expression has cap size zero. -/
theorem capSize_vexprE (o : Option ℕ) : Expr.capSize ws (X.vexprE F o) = 0 := by
  cases o <;> rfl

/-- The bent transport has one cap, at its output current. -/
theorem capSize_tauE (e₀ x a b c m c' m' : ℕ) :
    Expr.capSize ws (T.tauE e₀ x a b c m c' m') = (ws.word c').length := by
  simp [ReplayTable.tauE, bendOutE, bendInE]

/-- **The transport of a factor bends one one-letter current.** -/
theorem capSize_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : Expr.capSize ws (X.tauOpt F ws x o) ≤ 1 := by
  cases o with
  | none => simp [tauOpt]
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      simp
    rw [X.tauOpt_of_ne hE]
    obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
    obtain ⟨hω', lω'⟩ := X.transportMem s ω (h ω rfl) (ws.word x) oldX basedX
    have hm := fits.letter s _ hω' false
    rw [lω'] at hm
    simp [capSize_tauE, hm]

/-- **The transport of the two factors of a node bends two one-letter currents.** -/
theorem capSize_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) : Expr.capSize ws (X.pairTransE F ws x fb fa) ≤ 2 := by
  have h₁ := X.capSize_tauOpt fits hx hb
  have h₂ := X.capSize_tauOpt fits hx ha
  simp only [pairTransE, Expr.capSize_comp, Expr.capSize_tensor, capSize_idOpt]
  omega

/-- **The splitting of a joined factor bends one one-letter current.** -/
theorem capSize_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) : Expr.capSize ws (X.vjoinE F ω o) ≤ 1 := by
  cases o with
  | none => simp [vjoinE, capSize_idOpt]
  | some ω₂ =>
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ (h ω₂ rfl) ω hω
    have hs := fits.letter s _ hC false
    rw [lC] at hs
    simp [vjoinE, ReplayTable.currentSplitE, bendE, hs]

/-- **Prepending a factor bends at most two one-letter currents.** -/
theorem capSize_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    Expr.capSize ws (X.vprependE F ws o s fb fa) ≤ 2 := by
  cases o with
  | none => simp [vprependE, capSize_idOpt]
  | some ω =>
    cases s with
    | true =>
      have h₁ := X.capSize_vjoinE fits (ho ω rfl) hb
      simp only [vprependE, ↓reduceIte, Expr.capSize_tensor, capSize_idOpt]
      omega
    | false =>
      have hω := ho ω rfl
      have h₁ := X.capSize_vjoinE fits hω ha
      have h₂ := X.capSize_tauOpt fits (fits.crossLetter false ω hω) hb
      simp only [vprependE, Bool.false_eq_true, ↓reduceIte, Expr.capSize_comp, Expr.capSize_tensor, capSize_idOpt]
      omega

/-- **The normalization of a list of factors bends at most two one-letter currents per factor.** -/
theorem capSize_vnormE (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs → Expr.capSize ws (X.vnormE F ws fs) ≤ 2 * fs.length
  | [], _ => by simp [vnormE]
  | (o, s) :: fs, h => by
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := capSize_vnormE fits fs hfs
    have hok := X.factorOK_vnormF fits fs hfs
    have h₁ := X.capSize_vprependE fits (o := o) (s := s) (h (o, s) List.mem_cons_self) hok.1 hok.2
    simp only [vnormE, Expr.capSize_comp, Expr.capSize_tensor, capSize_idOpt, List.length_cons]
    omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
